"""Regenerate the actual degree-seven, zero-signed-opening original-field arithmetic modules."""
import argparse,hashlib,json
from pathlib import Path
from four_field_circuit import archive
from four_native_minors import native
from four_native_case import Case
from four_native_interpolate import interpolate
def main():
 a=argparse.ArgumentParser();a.add_argument('--repo',type=Path,required=True);a.add_argument('--emit',type=Path,required=True);a.add_argument('--compare',type=Path);o=a.parse_args()
 o.emit.mkdir(parents=True,exist_ok=True);assert not any(o.emit.iterdir()),'expected an empty generation directory'
 def base():
  return archive(o.repo,o.repo/'ai-generated/lean/RKCert/ReviewedNative',7,True)
 C,row,de=base();native(C,row,de,o.emit)
 print('original determinant and polynomial Bezout coefficients',len(C.items),'checked; maximum',max(C.stats))
 C,row,de=base();M=Case(C,row,de);M.contact();M.quadrature();M.finish(o.emit)
 C,row,de=base();interpolate(C,row,de,o.emit)
 modules=sorted(o.emit.glob('*.lean'));assert len(modules)==55
 h=hashlib.sha256()
 for f in modules:
  d=f.read_bytes()
  if o.compare:assert d==(o.compare/f.name).read_bytes(),f.name
  h.update((hashlib.sha256(d).hexdigest()+'  '+f.name+'\n').encode())
 print('original d7, signed zero, both quadratic values:',len(modules),'native source files,',sum(f.stat().st_size for f in modules),'bytes; source-list SHA256',h.hexdigest())
if __name__=='__main__':main()
