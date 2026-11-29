"""Optional exact real census. Calls FLINT's exact Vincent/Descartes count, not numerical polynomial roots."""
from projection import *
from ctypes.util import find_library
from pathlib import Path
import ctypes,flint
def count(L):
 lib=find_library('flint')
 if not lib:
  paths=sorted((Path(flint.__file__).resolve().parent.parent/'python_flint.libs').glob('libflint*'))
  if not paths:raise RuntimeError("Run with a shared FLINT, e.g. the python-flint 0.9 Linux wheel")
  lib=str(paths[0])
 dll=ctypes.CDLL(lib);P=ctypes.c_void_p
 for name,args,rest in [('fmpz_poly_init',[P],None),('fmpz_poly_clear',[P],None),('fmpz_poly_set_str',[P,ctypes.c_char_p],ctypes.c_int),('fmpz_poly_num_real_roots_vca',[P],ctypes.c_long)]:
  op=getattr(dll,name);op.argtypes=args;op.restype=rest
 out=[]
 for f,e in sorted(L,key=lambda z:z[0].degree()):
  # fmpz_poly_struct is a coefficient pointer and two lengths; leave extra aligned space.
  obj=(ctypes.c_long*32)();dll.fmpz_poly_init(obj)
  try:
   text=(str(f.degree()+1)+'  '+' '.join(str(x) for x in f.coeffs())).encode()
   assert dll.fmpz_poly_set_str(obj,text)==0
   nr=dll.fmpz_poly_num_real_roots_vca(obj)
  finally:dll.fmpz_poly_clear(obj)
  out.append(nr);print('exact real t census',f.degree(),e,nr,flush=True)
 assert out==[4,8,10,22,36,178] and sum(out)==258
if __name__=='__main__':count(study()[1])
