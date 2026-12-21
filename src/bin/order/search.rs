//! Untrusted bounded search. Every answer, including a counterexample,
//! goes back to Workspace::check before the caller may write it.
use splendida::order::{Error, Sign, Statement, Workspace, VARIABLES};
use std::collections::BTreeMap;
use std::fmt::Write;

type Poly = BTreeMap<u32, i128>;
const TERMS: usize = 64;
const POINTS: usize = 8192;
fn add(p: &mut Poly, k: u32, n: i128) -> Option<()> {
    let next = p.get(&k).copied().unwrap_or(0).checked_add(n)?;
    if next == 0 {
        p.remove(&k);
    } else {
        p.insert(k, next);
    }
    (p.len() <= TERMS).then_some(())
}
fn product(a: &Poly, b: &Poly) -> Option<Poly> {
    let mut out = Poly::new();
    for (&i, &x) in a {
        for (&j, &y) in b {
            let mut degree = 0;
            for shift in (0..32).step_by(4) {
                degree += ((i >> shift) & 15) + ((j >> shift) & 15)
            }
            if degree > 8 {
                return None;
            }
            add(&mut out, i + j, x.checked_mul(y)?)?;
        }
    }
    Some(out)
}
struct Atom {
    value: Poly,
    template: String,
    strict: bool,
    signed: bool,
}
fn push(atoms: &mut Vec<Atom>, value: Option<Poly>, template: String, strict: bool, signed: bool) {
    if let Some(value) = value {
        if !value.is_empty() {
            atoms.push(Atom {
                value,
                template,
                strict,
                signed,
            });
        }
    }
}
fn build_atoms(q: &Statement<'_>, terms: &[Poly], goal: Sign) -> Vec<Atom> {
    let h: Vec<_> = q.clauses().map(|(k, _)| k).collect();
    let names = q.variables();
    let mut atoms = vec![];
    let unit = Poly::from([(0, 1)]);
    // Generate ideal multiples with either sign via a signed integer coefficient.
    for i in 0..q.goal() {
        if h[i] != Sign::Eq {
            continue;
        }
        push(
            &mut atoms,
            Some(terms[i].clone()),
            format!("ideal {i} #"),
            false,
            true,
        );
        for (j, v) in names.iter().enumerate() {
            let x = Poly::from([(1 << (4 * j), 1)]);
            push(
                &mut atoms,
                product(&terms[i], &x),
                format!("ideal {i} # {v} *"),
                false,
                true,
            );
        }
    }
    if goal == Sign::Eq {
        return atoms;
    }
    push(&mut atoms, Some(unit), "term #".to_owned(), true, false);
    for i in 0..q.goal() {
        if h[i] == Sign::Eq {
            continue;
        }
        let strict = h[i] == Sign::Gt;
        push(
            &mut atoms,
            Some(terms[i].clone()),
            format!("term # {i}"),
            strict,
            false,
        );
        for j in i..q.goal() {
            if h[j] == Sign::Eq {
                continue;
            }
            if let Some(pair) = product(&terms[i], &terms[j]) {
                let both = strict && h[j] == Sign::Gt;
                push(
                    &mut atoms,
                    Some(pair.clone()),
                    format!("term # {i} {j}"),
                    both,
                    false,
                );
                for k in j..q.goal() {
                    if h[k] == Sign::Eq {
                        continue;
                    }
                    push(
                        &mut atoms,
                        product(&pair, &terms[k]),
                        format!("term # {i} {j} {k}"),
                        both && h[k] == Sign::Gt,
                        false,
                    );
                }
            }
        }
    }
    let mut bases: Vec<_> = names
        .iter()
        .enumerate()
        .map(|(i, x)| (x.to_string(), Poly::from([(1 << (4 * i), 1)])))
        .collect();
    for (i, a) in names.iter().enumerate() {
        for (j, b) in names.iter().enumerate().skip(i + 1) {
            for (op, sgn) in [("-", -1), ("+", 1)] {
                bases.push((
                    format!("{a} {b} {op}"),
                    Poly::from([(1 << (4 * i), 1), (1 << (4 * j), sgn)]),
                ))
            }
        }
    }
    for (expr, p) in bases {
        if let Some(sq) = product(&p, &p) {
            push(
                &mut atoms,
                Some(sq.clone()),
                format!("square # {expr}"),
                false,
                false,
            );
            for i in 0..q.goal() {
                if h[i] != Sign::Eq {
                    push(
                        &mut atoms,
                        product(&sq, &terms[i]),
                        format!("weighted # {i} {expr}"),
                        false,
                        false,
                    );
                }
            }
        }
    }
    atoms
}

// Phase I over a finite cone of proof atoms. Tableau rows share a positive
// denominator. We discard artificial columns on exit. A failed search,
// including nonexact division or numerical exhaustion, has no logical force.
const ROWS: usize = 192;
const COLS: usize = 1024;
const PIVOTS: usize = 256;
const CELLS: usize = 4_000_000;
fn phase_one(mut t: Vec<Vec<i128>>, n: usize) -> Option<(Vec<i128>, i128)> {
    let mut basis: Vec<_> = (n..n + t.len()).collect();
    let mut den = 1i128;
    let mut left = CELLS;
    for iteration in 0..=PIVOTS {
        if (0..t.len()).all(|i| basis[i] < n || t[i][n] == 0) {
            let mut weights = vec![0; n];
            for (i, &b) in basis.iter().enumerate() {
                if b < n {
                    weights[b] = t[i][n]
                }
            }
            return Some((weights, den));
        }
        if iteration == PIVOTS {
            return None;
        }
        left = left.checked_sub(t.len() * (n + 1))?;
        // Minimize remaining artificial mass, breaking ties by variable index.
        let mut enter = None;
        for j in 0..n {
            let mut gain = 0i128;
            for (row, &b) in t.iter().zip(&basis) {
                if b >= n {
                    gain = gain.checked_add(row[j])?;
                }
            }
            if gain > 0 {
                enter = Some(j);
                break;
            }
        }
        let j = enter?;
        let mut leave: Option<usize> = None;
        for (i, row) in t.iter().enumerate() {
            if row[j] <= 0 {
                continue;
            }
            if let Some(b) = leave {
                let u = row[n].checked_mul(t[b][j])?;
                let v = t[b][n].checked_mul(row[j])?;
                if (u, basis[i]) >= (v, basis[b]) {
                    continue;
                }
            }
            leave = Some(i)
        }
        let i = leave?;
        let pivot = t[i].clone();
        let p = pivot[j];
        for (k, row) in t.iter_mut().enumerate() {
            if k == i {
                continue;
            }
            let x = row[j];
            for (v, &y) in row.iter_mut().zip(&pivot) {
                let num = v.checked_mul(p)?.checked_sub(x.checked_mul(y)?)?;
                if num % den != 0 {
                    return None;
                }
                *v = num / den;
            }
            if row[n] < 0 {
                return None;
            }
        }
        den = p;
        basis[i] = j;
    }
    None
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}

fn cone(atoms: &[Atom], target: &Poly, strict: bool) -> Option<String> {
    // Add a negative column for each signed multiplier. A strict proof
    // additionally requires sum(strict weights) >= 1 after positive rescaling.
    let mut columns = vec![];
    let mut keys = std::collections::BTreeSet::new();
    keys.extend(target.keys().copied());
    for (i, a) in atoms.iter().enumerate() {
        columns.push((i, 1i128));
        if a.signed {
            columns.push((i, -1))
        }
        keys.extend(a.value.keys().copied());
        if keys.len() > ROWS {
            return None;
        }
    }
    let m = columns.len();
    let n = m + if strict { 2 } else { 0 };
    if keys.len() + usize::from(strict) > ROWS || n > COLS {
        return None;
    }
    let mut tableau = vec![];
    for key in keys {
        let b = target.get(&key).copied().unwrap_or(0);
        let sign = if b < 0 { -1 } else { 1 };
        let mut row = vec![0; n + 1];
        for (j, &(i, s)) in columns.iter().enumerate() {
            row[j] = atoms[i]
                .value
                .get(&key)
                .copied()
                .unwrap_or(0)
                .checked_mul(sign * s)?;
        }
        row[n] = b.checked_abs()?;
        if strict {
            row[m] = -row[n];
        }
        tableau.push(row);
    }
    if strict {
        let mut row = vec![0; n + 1];
        for (j, &(i, _)) in columns.iter().enumerate() {
            row[j] = i128::from(atoms[i].strict)
        }
        row[m + 1] = -1;
        row[n] = 1;
        tableau.push(row);
    }
    let (weights, den) = phase_one(tableau, n)?;
    let scale = if strict {
        den.checked_add(weights[m])?
    } else {
        den
    };
    let mut amounts = vec![0i128; atoms.len()];
    for (&(i, s), &w) in columns.iter().zip(&weights) {
        amounts[i] = amounts[i].checked_add(w.checked_mul(s)?)?;
    }
    let d = amounts
        .iter()
        .fold(scale as u128, |a, b| gcd(a, b.unsigned_abs())) as i128;
    let mut proof = format!("scale {}\n", scale / d);
    for (a, k) in atoms.iter().zip(amounts) {
        if k != 0 {
            proof.push_str(&a.template.replace('#', &(k / d).to_string()));
            proof.push('\n');
        }
    }
    Some(proof)
}

fn produce(tag: &str, stmt: &[u8], pt: &[i128], proof: &str) -> Result<Vec<u8>, Error> {
    let mut out = format!(
        "{tag}\n{}at",
        std::str::from_utf8(stmt).map_err(|_| Error::Syntax)?
    );
    for v in pt {
        let _ = write!(out, " {v}");
    }
    out.push('\n');
    out.push_str(proof);
    Ok(out.into_bytes())
}

// Recover an exact multivariate square using the leading monomial in
// lexicographic order. No factorization or floating-point root tests.
fn square_root(p: &Poly) -> Option<Poly> {
    let (&lead, &v) = p.last_key_value()?;
    if lead & 0x1111_1111 != 0 || v < 1 {
        return None;
    }
    let a = v.isqrt();
    if a * a != v {
        return None;
    }
    let top = lead >> 1;
    let mut root = Poly::from([(top, a)]);
    for _ in 0..TERMS {
        let mut r = p.clone();
        for (k, c) in product(&root, &root)? {
            add(&mut r, k, c.checked_neg()?)?
        }
        if r.is_empty() {
            return Some(root);
        }
        let (&m, &c) = r.last_key_value()?;
        if (0..VARIABLES).any(|i| ((m >> (4 * i)) & 15) < ((top >> (4 * i)) & 15)) {
            return None;
        }
        let key = m - top;
        if key >= *root.first_key_value()?.0 || c % (2 * a) != 0 {
            return None;
        }
        root.insert(key, c / (2 * a));
    }
    None
}
fn postfix(p: &Poly, names: &[&str]) -> String {
    let mut out = String::new();
    for (j, (&key, &c)) in p.iter().enumerate() {
        if j != 0 {
            out.push(' ')
        }
        let _ = write!(out, "{c}");
        for (i, x) in names.iter().enumerate() {
            for _ in 0..((key >> (4 * i)) & 15) {
                let _ = write!(out, " {x} *");
            }
        }
        if j != 0 {
            out.push_str(" +")
        }
    }
    out
}
// Try a single signed degree-two monomial multiple of a supplied equality.
// This is a bounded production heuristic, never an extra inference rule.
fn modulo_square(q: &Statement<'_>, ps: &[Poly]) -> Option<String> {
    let target = &ps[q.goal()];
    let names = q.variables();
    if let Some(root) = square_root(target) {
        return Some(format!("scale 1\nsquare 1 {}\n", postfix(&root, names)));
    }
    let mut multipliers = vec![0];
    for i in 0..names.len() {
        multipliers.push(1 << (4 * i));
        for j in i..names.len() {
            multipliers.push((1 << (4 * i)) + (1 << (4 * j)))
        }
    }
    for (i, (kind, _)) in q.clauses().take(q.goal()).enumerate() {
        if kind != Sign::Eq {
            continue;
        }
        for &m in &multipliers {
            for s in [1, -1] {
                let u = Poly::from([(m, s)]);
                let Some(adjustment) = product(&u, &ps[i]) else {
                    continue;
                };
                let mut r = target.clone();
                if adjustment
                    .into_iter()
                    .try_for_each(|(k, c)| add(&mut r, k, c.checked_neg()?))
                    .is_none()
                {
                    continue;
                }
                if let Some(root) = square_root(&r) {
                    return Some(format!(
                        "scale 1\nideal {i} {}\nsquare 1 {}\n",
                        postfix(&u, names),
                        postfix(&root, names)
                    ));
                }
            }
        }
    }
    None
}

// Order variables by the number of hypotheses that become decidable,
// breaking ties by occurrence. Try exact integer boundaries of affine
// slices before a small fallback grid. This only suggests points. Every
// returned witness is tested on the original expression order.
struct Plan<'a> {
    clauses: &'a [Poly],
    kind: Vec<Sign>,
    order: Vec<usize>,
    ready: Vec<Vec<usize>>,
    wide: bool,
}
fn support(p: &Poly) -> u32 {
    p.keys().fold(0, |m, k| m | *k)
}
fn partial(p: &Poly, x: &[i128], skip: usize) -> Option<(i128, i128)> {
    let (mut a, mut b) = (0i128, 0i128);
    for (&k, &v) in p {
        let mut val = v;
        for (j, t) in x.iter().enumerate() {
            if j != skip {
                val = val.checked_mul(t.checked_pow((k >> (4 * j)) & 15)?)?;
            }
        }
        match (k >> (skip * 4)) & 15 {
            0 => b = b.checked_add(val)?,
            1 => a = a.checked_add(val)?,
            _ => return None,
        }
    }
    Some((a, b))
}
impl<'a> Plan<'a> {
    fn new(q: &Statement<'_>, p: &'a [Poly]) -> Self {
        let kind = q.clauses().map(|(s, _)| s).collect();
        let mut order = vec![];
        let mut ready = vec![];
        let masks: Vec<_> = p.iter().map(support).collect();
        let mut assigned = 0u32;
        for _ in 0..q.variables().len() {
            let Some(i) = (0..q.variables().len())
                .filter(|&i| assigned & (15 << (4 * i)) == 0)
                .max_by_key(|&i| {
                    let v = 15 << (4 * i);
                    let mut fired = 0;
                    let mut count = 0;
                    for m in &masks[..q.goal()] {
                        if m & v != 0 {
                            fired += usize::from(m & !(assigned | v) == 0);
                            count += 1;
                        }
                    }
                    (fired, count)
                })
            else {
                break;
            };
            let v = 15 << (4 * i);
            assigned |= v;
            ready.push(
                (0..q.goal())
                    .filter(|&j| masks[j] & v != 0 && masks[j] & !assigned == 0)
                    .collect(),
            );
            order.push(i);
        }
        Self {
            clauses: p,
            kind,
            order,
            ready,
            wide: false,
        }
    }
    fn find(&mut self, q: &Statement<'_>, point: &mut [i128], negative: bool) -> bool {
        for wide in [false, true] {
            self.wide = wide;
            let mut steps = POINTS;
            point.fill(0);
            if self.visit(q, point, 0, &mut steps, negative) {
                return true;
            }
        }
        false
    }
    fn visit(
        &self,
        q: &Statement<'_>,
        x: &mut [i128],
        d: usize,
        budget: &mut usize,
        negative: bool,
    ) -> bool {
        if d == x.len() {
            return matches!(q.point(x),Ok(Some(ok)) if ok!=negative);
        }
        if *budget == 0 {
            return false;
        }
        let i = self.order[d];
        let mut values = vec![0, 1, -1];
        for &j in &self.ready[d] {
            if let Some((a, b)) = partial(&self.clauses[j], x, i) {
                if let Some(center) = b.checked_neg().and_then(|n| n.checked_div(a)) {
                    for step in [0, 1, -1] {
                        if let Some(t) = center.checked_add(step) {
                            values.push(t)
                        }
                    }
                }
            }
        }
        values.extend([2, -2, 3, -3, 4, -4]);
        // With one variable left, its affine roots will be tested directly.
        // Widen the penultimate coordinate to catch sparse integer sections.
        if self.wide
            && d + 2 == x.len()
            && self.ready[d + 1].iter().any(|&j| self.kind[j] == Sign::Eq)
        {
            for m in 5..=128 {
                values.extend([m, -m]);
            }
        }
        'next: for (j, &t) in values.iter().enumerate() {
            if values[..j].contains(&t) {
                continue;
            }
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            x[i] = t;
            for &h in &self.ready[d] {
                if let Some((a, b)) = partial(&self.clauses[h], x, i) {
                    if let Some(y) = a.checked_mul(t).and_then(|x| x.checked_add(b)) {
                        if !match self.kind[h] {
                            Sign::Eq => y == 0,
                            Sign::Gt => y > 0,
                            Sign::Ge => y >= 0,
                        } {
                            continue 'next;
                        }
                    }
                }
            }
            if self.visit(q, x, d + 1, budget, negative) {
                return true;
            }
        }
        false
    }
}

pub fn propose(ws: &mut Workspace<TERMS>, stmt: &[u8]) -> Result<Option<Vec<u8>>, Error> {
    let q = ws.read(stmt)?;
    let goal = q.clauses().last().ok_or(Error::Syntax)?.0;
    let polys: Vec<Poly> = (0..=q.goal()).map(|i| ws.terms(i).collect()).collect();
    let mut plan = Plan::new(&q, &polys);
    let mut point = [0i128; VARIABLES];
    let point = &mut point[..q.variables().len()];
    match q.point(point) {
        Ok(Some(false)) => return produce("SPX1", stmt, point, "").map(Some),
        Ok(_) | Err(Error::Limit(_)) => {}
        Err(e) => return Err(e),
    }
    if plan.find(&q, point, false) {
        let target = &polys[q.goal()];
        if goal == Sign::Ge && !target.is_empty() {
            if let Some(lines) = modulo_square(&q, &polys) {
                return produce("SPE1", stmt, point, &lines).map(Some);
            }
        }
        let proof = if target.is_empty() && goal != Sign::Gt {
            Some("scale 1\n".to_string())
        } else {
            let candidates = build_atoms(&q, &polys, goal);
            let degree = |p: &Poly| {
                p.keys()
                    .map(|k| (0..VARIABLES).map(|i| k >> (4 * i) & 15).sum::<u32>())
                    .max()
                    .unwrap_or(0)
            };
            let bound = degree(target).max(2);
            let (mut small, large): (Vec<_>, Vec<_>) = candidates
                .into_iter()
                .partition(|a| degree(&a.value) <= bound);
            cone(&small, target, goal == Sign::Gt).or_else(|| {
                if large.is_empty() {
                    return None;
                }
                small.extend(large);
                cone(&small, target, goal == Sign::Gt)
            })
        };
        if let Some(proof) = proof {
            return produce("SPE1", stmt, point, &proof).map(Some);
        }
    }
    if plan.find(&q, point, true) {
        return produce("SPX1", stmt, point, "").map(Some);
    }
    Ok(None)
}
