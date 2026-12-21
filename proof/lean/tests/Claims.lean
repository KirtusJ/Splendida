import Splendida

open Splendida

example : Claim 10 [0x83,0xff,11,0x19,0xc0,0xf7,0xd8,0xc3] :=
  certify _ _ rfl

example : review (packet 10 0 0 0 [0x31,0xc0,0x83,0xff,11,0x0f,0x96,0xc0,0xc3]) =
    .mismatch 11 true false := by decide +kernel

example : review (packet 255 255 255 255 [0x31,0xc0,0x83,0xff,0,0x0f,0x92,0xc0,0xc3]) =
    .mismatch 0 false true := by decide +kernel

example : review (packet 10 0 0 0 [0x83,0xff,11,0x1b,0xc0,0xf7,0xd8,0xc3]) =
    .outside := by decide +kernel

#print axioms Splendida.acceptedIff
#print axioms Splendida.explains
#print axioms Splendida.unsupported
