//! Exact ordered-polynomial sequents. No proof search, heap, file access or solver here.
//! The caller, not the proof, selects the proposition. See docs/order.md for the rules.
use core::str;

pub const STATEMENT_BYTES: usize = 4096;
pub const EVIDENCE_BYTES: usize = 16384;
pub const VARIABLES: usize = 8;
pub const HYPOTHESES: usize = 8;
pub const MAX_LINES: usize = 64;
pub const MAX_FACTORS: usize = 8;
pub const DEPTH: usize = 16;
pub const MAX_DEGREE: u32 = 8;
pub const PRODUCTS: usize = 262144;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Limit {
    Integer,
    Degree,
    Stack,
    Terms,
    Products,
    Lines,
    Factors,
    Statement,
    Evidence,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Error {
    Syntax,
    Binding,
    Point,
    Identity,
    Strictness,
    Counterexample,
    Disagreement,
    Limit(Limit),
}
use Error::{Limit as Exhausted, Syntax};
type Checked<T> = Result<T, Error>;
type Number = i128;
const OVERFLOW: Error = Exhausted(Limit::Integer);

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Domain {
    Integers,
    Reals,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Sign {
    Eq,
    Ge,
    Gt,
}
impl Sign {
    fn accepts(self, n: Number) -> bool {
        match self {
            Self::Eq => n == 0,
            Self::Ge => n >= 0,
            Self::Gt => n > 0,
        }
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Verdict {
    Proved,
    Refuted,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct Report {
    pub verdict: Verdict,
    pub domain: Domain,
    pub scale: Number,
    pub used: u8,
    pub summands: usize,
    pub products: usize,
    pub strict: bool,
}

/// A verdict borrows the exact receiver statement and evidence. Only
/// `check` constructs a receipt. Detached reports are for display only.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct Receipt<'a> {
    statement: &'a [u8],
    evidence: &'a [u8],
    report: Report,
}
impl<'a> Receipt<'a> {
    pub fn statement(&self) -> &'a [u8] {
        self.statement
    }
    pub fn evidence(&self) -> &'a [u8] {
        self.evidence
    }
    pub fn report(&self) -> Report {
        self.report
    }
}

// Little-endian nibbles encode powers of variables in declaration order.
// Invariant: each entry has total degree <= 8. Check the degree *before*
// adding packed keys so no carry can change a neighbouring exponent.
fn degree(p: u32) -> u32 {
    (0..VARIABLES).map(|i| (p >> (4 * i)) & 15).sum()
}

#[derive(Clone, Copy)]
struct Poly<const N: usize> {
    len: usize,
    key: [u32; N],
    val: [Number; N],
}
impl<const N: usize> Poly<N> {
    const EMPTY: Self = Self {
        len: 0,
        key: [0; N],
        val: [0; N],
    };
    fn clear(&mut self) {
        self.len = 0
    }
    fn iter(&self) -> impl ExactSizeIterator<Item = (u32, Number)> + '_ {
        (0..self.len).map(|i| (self.key[i], self.val[i]))
    }
    fn insert(&mut self, k: u32, v: Number, subtract: bool) -> Checked<()> {
        if v == 0 {
            return Ok(());
        }
        let at = self.key[..self.len].binary_search(&k);
        let old = at.map_or(0, |i| self.val[i]);
        let new = (if subtract {
            old.checked_sub(v)
        } else {
            old.checked_add(v)
        })
        .ok_or(OVERFLOW)?;
        match at {
            Ok(i) if new == 0 => {
                self.key.copy_within(i + 1..self.len, i);
                self.val.copy_within(i + 1..self.len, i);
                self.len -= 1;
            }
            Ok(i) => self.val[i] = new,
            Err(i) => {
                if self.len == N {
                    return Err(Exhausted(Limit::Terms));
                }
                self.key.copy_within(i..self.len, i + 1);
                self.val.copy_within(i..self.len, i + 1);
                self.key[i] = k;
                self.val[i] = new;
                self.len += 1;
            }
        }
        Ok(())
    }
    fn set(&mut self, k: u32, v: Number) -> Checked<()> {
        self.clear();
        self.insert(k, v, false)
    }
    fn add(&mut self, rhs: &Self, subtract: bool) -> Checked<()> {
        for (k, v) in rhs.iter() {
            self.insert(k, v, subtract)?
        }
        Ok(())
    }
    fn mul(&mut self, l: &Self, r: &Self, budget: &mut usize) -> Checked<()> {
        self.clear();
        for (a, x) in l.iter() {
            for (b, y) in r.iter() {
                *budget = budget.checked_sub(1).ok_or(Exhausted(Limit::Products))?;
                if degree(a) + degree(b) > MAX_DEGREE {
                    return Err(Exhausted(Limit::Degree));
                }
                self.insert(a + b, x.checked_mul(y).ok_or(OVERFLOW)?, false)?
            }
        }
        Ok(())
    }
    fn scale(&mut self, factor: Number) -> Checked<()> {
        for x in &mut self.val[..self.len] {
            *x = x.checked_mul(factor).ok_or(OVERFLOW)?
        }
        Ok(())
    }
}

fn document(s: &[u8]) -> Checked<&str> {
    if !s.ends_with(b"\n") || s.iter().any(|b| *b != b'\n' && !(32..=126).contains(b)) {
        return Err(Syntax);
    }
    let text = str::from_utf8(s).map_err(|_| Syntax)?;
    if text
        .split_terminator('\n')
        .any(|l| l.is_empty() || l.starts_with(' ') || l.ends_with(' ') || l.contains("  "))
    {
        return Err(Syntax);
    }
    Ok(text)
}

fn number(word: &str) -> Checked<Number> {
    if word == "0" {
        return Ok(0);
    }
    let mag = word.strip_prefix('-').unwrap_or(word);
    if mag.is_empty() || mag.starts_with('0') || !mag.bytes().all(|x| x.is_ascii_digit()) {
        return Err(Syntax);
    }
    word.parse().map_err(|_| OVERFLOW)
}
fn weight(word: &str) -> Checked<Number> {
    let w = number(word)?;
    if w <= 0 {
        return Err(Syntax);
    }
    Ok(w)
}
fn parts(l: &str) -> Checked<(&str, &str)> {
    l.split_once(' ').ok_or(Syntax)
}

#[derive(Clone, Copy)]
struct Clause<'a> {
    kind: Sign,
    expression: &'a str,
}
impl<'a> Clause<'a> {
    const EMPTY: Self = Self {
        kind: Sign::Eq,
        expression: "",
    };
    fn parse(row: &'a str) -> Checked<Self> {
        let (op, expression) = parts(row)?;
        let kind = match op {
            "eq" => Sign::Eq,
            "ge" => Sign::Ge,
            "gt" => Sign::Gt,
            _ => return Err(Syntax),
        };
        Ok(Self { kind, expression })
    }
}

// Parsed descriptions are for proof producers and inspection. Only check()
// returns a verdict, and it always starts over with the receiver's bytes.
pub struct Statement<'a> {
    domain: Domain,
    vars: [&'a str; VARIABLES],
    n: usize,
    clauses: [Clause<'a>; HYPOTHESES + 1],
    goal: usize,
}
impl<'a> Statement<'a> {
    fn parse(raw: &'a [u8]) -> Checked<Self> {
        if raw.len() > STATEMENT_BYTES {
            return Err(Exhausted(Limit::Statement));
        }
        let mut lines = document(raw)?.split_terminator('\n');
        let mut header = lines.next().ok_or(Syntax)?.split(' ');
        if header.next() != Some("SPO1") {
            return Err(Syntax);
        }
        let domain = match header.next() {
            Some("Z") => Domain::Integers,
            Some("R") => Domain::Reals,
            _ => return Err(Syntax),
        };
        let mut vars = [""; VARIABLES];
        let mut n = 0;
        for x in header {
            if n == VARIABLES
                || x.len() > 24
                || x.is_empty()
                || !x.bytes().all(|c| c.is_ascii_lowercase())
                || vars[..n].contains(&x)
            {
                return Err(Syntax);
            }
            vars[n] = x;
            n += 1;
        }
        if n == 0 {
            return Err(Syntax);
        }
        let mut clauses = [Clause::EMPTY; HYPOTHESES + 1];
        let goal = Clause::parse(
            lines
                .next_back()
                .and_then(|s| s.strip_prefix("goal "))
                .ok_or(Syntax)?,
        )?;
        let mut h = 0;
        for s in lines {
            if h == HYPOTHESES {
                return Err(Syntax);
            }
            clauses[h] = Clause::parse(s)?;
            h += 1;
        }
        clauses[h] = goal;
        Ok(Self {
            domain,
            vars,
            n,
            clauses,
            goal: h,
        })
    }
    pub fn domain(&self) -> Domain {
        self.domain
    }
    pub fn variables(&self) -> &[&'a str] {
        &self.vars[..self.n]
    }
    pub fn goal(&self) -> usize {
        self.goal
    }
    pub fn clauses(&self) -> impl ExactSizeIterator<Item = (Sign, &'a str)> + '_ {
        self.clauses[..=self.goal]
            .iter()
            .map(|s| (s.kind, s.expression))
    }
    fn var(&self, t: &str) -> Option<usize> {
        self.variables().iter().position(|x| *x == t)
    }
    /// Evaluate the original postfix expressions at an integer point, even for R.
    /// None means a violated hypothesis. Some(false) is a genuine counterexample.
    pub fn point(&self, values: &[Number]) -> Checked<Option<bool>> {
        if values.len() != self.n {
            return Err(Error::Point);
        }
        for (i, (kind, expr)) in self.clauses().enumerate() {
            let mut stack = [0i128; DEPTH];
            let mut sp = 0usize;
            for t in expr.split(' ') {
                if matches!(t, "+" | "-" | "*") {
                    if sp < 2 {
                        return Err(Syntax);
                    }
                    sp -= 1;
                    let (x, y) = (stack[sp - 1], stack[sp]);
                    stack[sp - 1] = match t {
                        "+" => x.checked_add(y),
                        "-" => x.checked_sub(y),
                        _ => x.checked_mul(y),
                    }
                    .ok_or(OVERFLOW)?;
                } else {
                    if sp == DEPTH {
                        return Err(Exhausted(Limit::Stack));
                    }
                    stack[sp] = if let Some(j) = self.var(t) {
                        values[j]
                    } else {
                        number(t)?
                    };
                    sp += 1;
                }
            }
            if sp != 1 {
                return Err(Syntax);
            }
            let ok = kind.accepts(stack[0]);
            if i == self.goal {
                return Ok(Some(ok));
            }
            if !ok {
                return Ok(None);
            }
        }
        Err(Syntax)
    }
}

/// Fixed-capacity caller-owned scratch. The coefficient and degree bounds apply
/// to intermediates too. Truncation is never a rule of this calculus.
pub struct Workspace<const N: usize = 64> {
    normalized: [Poly<N>; HYPOTHESES + 1],
    stack: [Poly<N>; DEPTH],
    scratch: Poly<N>,
    item: Poly<N>,
    sum: Poly<N>,
    remaining: usize,
}
impl<const N: usize> Default for Workspace<N> {
    fn default() -> Self {
        Self::new()
    }
}
impl<const N: usize> Workspace<N> {
    pub const fn new() -> Self {
        Self {
            normalized: [Poly::EMPTY; HYPOTHESES + 1],
            stack: [Poly::EMPTY; DEPTH],
            scratch: Poly::EMPTY,
            item: Poly::EMPTY,
            sum: Poly::EMPTY,
            remaining: PRODUCTS,
        }
    }
    fn expression(&mut self, claim: &Statement<'_>, expr: &str) -> Checked<()> {
        let mut sp = 0;
        for t in expr.split(' ') {
            if matches!(t, "+" | "-" | "*") {
                if sp < 2 {
                    return Err(Syntax);
                }
                sp -= 1;
                let (lhs, rhs) = self.stack.split_at_mut(sp);
                let a = &mut lhs[sp - 1];
                if t == "*" {
                    self.scratch.mul(a, &rhs[0], &mut self.remaining)?;
                    core::mem::swap(a, &mut self.scratch);
                } else {
                    a.add(&rhs[0], t == "-")?
                }
            } else {
                if sp == DEPTH {
                    return Err(Exhausted(Limit::Stack));
                }
                if let Some(i) = claim.var(t) {
                    self.stack[sp].set(1 << (4 * i), 1)?
                } else {
                    self.stack[sp].set(0, number(t)?)?
                }
                sp += 1;
            }
        }
        if sp != 1 {
            return Err(Syntax);
        }
        Ok(())
    }
    /// Prepare normalized forms for a producer. Invalidates earlier forms.
    pub fn read<'a>(&mut self, raw: &'a [u8]) -> Checked<Statement<'a>> {
        self.remaining = PRODUCTS;
        self.sum.clear();
        for p in &mut self.normalized {
            p.clear()
        }
        let claim = Statement::parse(raw)?;
        for (i, (_, expr)) in claim.clauses().enumerate() {
            self.expression(&claim, expr)?;
            core::mem::swap(&mut self.normalized[i], &mut self.stack[0]);
        }
        Ok(claim)
    }
    /// Terms from the last successful read. The key packs powers in 4-bit
    /// lanes with the first declared variable in the least significant lane.
    pub fn terms(&self, i: usize) -> impl Iterator<Item = (u32, Number)> + '_ {
        self.normalized.get(i).into_iter().flat_map(Poly::iter)
    }

    fn factor(&mut self, i: usize) -> Checked<()> {
        self.scratch
            .mul(&self.item, &self.normalized[i], &mut self.remaining)?;
        core::mem::swap(&mut self.scratch, &mut self.item);
        Ok(())
    }
    fn add_line(&mut self, claim: &Statement<'_>, line: &str, report: &mut Report) -> Checked<()> {
        let (tag, tail) = parts(line)?;
        let mut index = |token: &str| -> Checked<usize> {
            let i = usize::try_from(number(token)?).map_err(|_| Syntax)?;
            if i >= claim.goal {
                return Err(Syntax);
            }
            report.used |= 1 << i;
            Ok(i)
        };
        if claim.clauses[claim.goal].kind == Sign::Eq && tag != "ideal" {
            return Err(Syntax);
        }
        match tag {
            "term" => {
                let mut rest = tail.split(' ');
                self.item.set(0, weight(rest.next().ok_or(Syntax)?)?)?;
                let mut strict = true;
                for (k, x) in rest.enumerate() {
                    if k >= MAX_FACTORS {
                        return Err(Exhausted(Limit::Factors));
                    }
                    let i = index(x)?;
                    strict &= claim.clauses[i].kind == Sign::Gt;
                    self.factor(i)?;
                }
                report.strict |= strict;
            }
            "ideal" => {
                let (h, expr) = parts(tail)?;
                let i = index(h)?;
                if claim.clauses[i].kind != Sign::Eq {
                    return Err(Syntax);
                }
                self.expression(claim, expr)?;
                core::mem::swap(&mut self.item, &mut self.stack[0]);
                self.factor(i)?;
            }
            "weighted" | "square" => {
                let (w, expr) = parts(tail)?;
                let w = weight(w)?;
                let (expr, by) = if tag == "weighted" {
                    let (t, e) = parts(expr)?;
                    (e, Some(index(t)?))
                } else {
                    (expr, None)
                };
                self.expression(claim, expr)?;
                self.item
                    .mul(&self.stack[0], &self.stack[0], &mut self.remaining)?;
                self.item.scale(w)?;
                if let Some(i) = by {
                    self.factor(i)?
                }
            }
            _ => return Err(Syntax),
        }
        self.sum.add(&self.item, false)?;
        report.summands += 1;
        Ok(())
    }
    /// Check a proof or a concrete counterexample for exactly the supplied statement.
    /// Any failure, including an exceeded resource budget, carries no logical verdict.
    pub fn check<'a>(&mut self, statement: &'a [u8], evidence: &'a [u8]) -> Checked<Receipt<'a>> {
        let report = self.assess(statement, evidence)?;
        Ok(Receipt {
            statement,
            evidence,
            report,
        })
    }

    fn assess(&mut self, statement: &[u8], evidence: &[u8]) -> Checked<Report> {
        if evidence.len() > EVIDENCE_BYTES {
            return Err(Exhausted(Limit::Evidence));
        }
        let claim = self.read(statement)?;
        let (tag, body) = document(evidence)?.split_once('\n').ok_or(Syntax)?;
        let verdict = match tag {
            "SPE1" => Verdict::Proved,
            "SPX1" => Verdict::Refuted,
            _ => return Err(Syntax),
        };
        let body = body
            .as_bytes()
            .strip_prefix(statement)
            .ok_or(Error::Binding)?;
        let mut lines = str::from_utf8(body)
            .map_err(|_| Syntax)?
            .split_terminator('\n');
        let point = lines
            .next()
            .and_then(|s| s.strip_prefix("at "))
            .ok_or(Syntax)?;
        let mut values = [0i128; VARIABLES];
        let mut args = point.split(' ');
        for v in &mut values[..claim.n] {
            *v = number(args.next().ok_or(Syntax)?)?
        }
        if args.next().is_some() {
            return Err(Syntax);
        }
        let yes = claim.point(&values[..claim.n])?.ok_or(Error::Point)?;
        let mut report = Report {
            verdict,
            domain: claim.domain,
            scale: 1,
            used: 0,
            summands: 0,
            products: PRODUCTS - self.remaining,
            strict: false,
        };
        if verdict == Verdict::Refuted {
            if lines.next().is_some() {
                return Err(Syntax);
            }
            if yes {
                return Err(Error::Counterexample);
            }
            return Ok(report);
        }
        report.scale = weight(
            lines
                .next()
                .and_then(|s| s.strip_prefix("scale "))
                .ok_or(Syntax)?,
        )?;
        for (i, line) in lines.enumerate() {
            if i >= MAX_LINES {
                return Err(Exhausted(Limit::Lines));
            }
            self.add_line(&claim, line, &mut report)?;
        }
        report.products = PRODUCTS - self.remaining;
        let rhs = &self.normalized[claim.goal];
        if self.sum.len != rhs.len {
            return Err(Error::Identity);
        }
        for ((i, c), (j, d)) in self.sum.iter().zip(rhs.iter()) {
            if i != j || c != d.checked_mul(report.scale).ok_or(OVERFLOW)? {
                return Err(Error::Identity);
            }
        }
        if claim.clauses[claim.goal].kind == Sign::Gt && !report.strict {
            return Err(Error::Strictness);
        }
        // Deliberate cross-check against the independent source-order evaluator.
        if !yes {
            return Err(Error::Disagreement);
        }
        Ok(report)
    }
}
