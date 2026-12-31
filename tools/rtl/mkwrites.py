#!/usr/bin/env python3
"""Generate a host write theorem for each address from 1 through 63.

    mkwrites.py DIRECTORY     (lean/Rtl)

The theorems are about the chip of the model with its parts listed one by one (`mk` in
`Rtl/ChipA.lean`), and say what the write does to each part by itself. `post_mk` in `Rtl/ChipB.lean`
puts them together. They go into the files ChipW0.lean to ChipW5.lean, so that Lean can check them in
parallel.
"""
import sys
R=sys.argv[1]+"/"   # lean/Rtl
head='''import Rtl.ChipA
set_option linter.all false

/-!
# What a write by the host does, address by address (%d of %d)

The theorem `w_a` is about a write to the register address `a`, on the chip of the model with its
parts listed one by one (`mk`). It says what the write does to each part by itself: to the three
machines, to their settings, and to the registers that they share. `post_mk` in `Rtl/ChipB.lean` puts
the addresses together. The theorems are spread over %d files, so that Lean can check them in
parallel.

Written by `tools/rtl/mkwrites.py`.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge (MOp preM postM clockM stepSM_def)

variable (s0 s1 s2 : SMState) (c0 c1 c2 : SMConfig) (im : Fin 32 → BitVec 16) (en : BitVec 4) (sh : Shared) (g : GpioCfg)
  (y1 y2 : BitVec 20)
'''
st='(mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2)'
addrs=list(range(1,64)); N=6
for j in range(N):
    L=[head%(j+1,N,N)]
    for a in addrs[j::N]:
        o=f'(some (.write {a}#7 v))'
        stmt=f'''/-- A write to address {a}. -/
theorem w_{a} (v : Word) : {st}.hostWrite {a}#7 v =
    mk (postM (opFor 0 {o}) s0) (postM (opFor 1 {o}) s1) (postM (opFor 2 {o}) s2) (cfgW 0 {o} c0) (cfgW 1 {o} c1)
      (cfgW 2 {o} c2) im (enW {o} en) {{ sh with irq := irqW {o} sh.irq }} (gpioW {o} g) y1 y2 := '''
        if a in (16,17,18):
            k=a-16
            args=['_','_','_']; args[k]=f'(if s{k}.tx.isFull then _ else _)'
            stmt+=f'''by
  show (if s{k}.tx.isFull then _ else _ : ChipState) = mk {' '.join(args)} _ _ _ _ _ _ _ _ _
  split <;> rfl'''
        else: stmt+='rfl'
        L.append(stmt)
    L.append('\nend Rtl.Chip\n')
    open(R+f'ChipW{j}.lean','w').write('\n'.join(L))
