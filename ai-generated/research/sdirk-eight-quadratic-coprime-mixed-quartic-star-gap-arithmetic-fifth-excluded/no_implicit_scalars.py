"""Guard against python-flint's (truthy) zero fq_default. Correct certificates never use this operation."""
from flint import fq_default,fq_default_ctx
def reject(x):raise TypeError('Use explicit is_zero/degree/equality for a finite-extension scalar')
fq_default.__bool__=reject
for s in (fq_default_ctx(13,2).zero(),fq_default_ctx(13,2).one()):
 try:bool(s)
 except TypeError:pass
 else:raise AssertionError('truthiness guard not installed')
