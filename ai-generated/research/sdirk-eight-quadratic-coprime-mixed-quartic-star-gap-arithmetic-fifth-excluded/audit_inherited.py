"""Negative control: forbid ALL implicit scalar extension-field truthiness throughout a prior finite-kernel replay."""
from pathlib import Path
import sys,runpy,os
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-arithmetic-early-finite'))
from flint import fq_default,fq_default_ctx
def blocked(x):
 raise RuntimeError('implicit fq_default scalar truthiness is not a valid algebraic decision')
fq_default.__bool__=blocked
for q in (fq_default_ctx(13,2).zero(),fq_default_ctx(13,2).one()):
 try:bool(q)
 except RuntimeError:pass
 else:raise AssertionError('negative control failed')
print('raising negative control on both zero and nonzero extension-field scalars installed',flush=True)
from sixclose_fast import pack
from finite import main
for p in (65537,65521):
 for i in (4,5,2):print('checked all original cubic-sixth exception components with no implicit scalar bool',p,i,len(pack(p,i)),flush=True)
main()
print('entire finite bound and physical noncubic-sixth replay passed when bool(fq_default) raises',flush=True)
