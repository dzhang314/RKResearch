"""Emit a full original scalar case; split six interpolation proofs without changing their terms."""
from pathlib import Path
import argparse,hashlib,json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'sdirk-eight-depth-seven-d7-signed-zero-four-moments-native'))
from four_field_circuit import archive,section,end
from four_native_minors import native
from four_native_case import Case
from four_native_interpolate import interpolate

def gen(repo,folder,degree,zr,compare=None):
 folder.mkdir(parents=True,exist_ok=True);assert not any(folder.iterdir()),'expected empty generation directory'
 def context():return archive(repo,repo/'ai-generated/lean/RKCert/ReviewedNative',degree,zr)
 C,row,de=context();native(C,row,de,folder)
 print('original determinant and polynomial Bezout coefficients',len(C.items),'checked; maximum',max(C.stats))
 C,row,de=context();M=Case(C,row,de);M.contact();M.quadrature();M.finish(folder)
 C,row,de=context()
 # Isolate each semantic proof so the repeatable per-module verification stays below 30 seconds.
 emit=C.emit
 def bounded_emit(folder,per):
  parts=[]
  for k,v in C.sems:
   if k!='Shapes':parts.append((k,v));continue
   ws=v.strip().split('theorem fit');assert ws[0]=='' and len(ws)==7
   for i,s in enumerate(ws[1:]):parts.append(('Shape'+str(i),'theorem fit'+s.rstrip()+'\n'))
  C.sems=parts
  return emit(folder,per)
 C.emit=bounded_emit;interpolate(C,row,de,folder)
 units=sorted(folder.glob('*.lean'));h=hashlib.sha256()
 for q in units:
  if compare:assert q.read_bytes()==(compare/q.name).read_bytes(),q.name
  h.update((hashlib.sha256(q.read_bytes()).hexdigest()+'  '+q.name+'\n').encode())
 print(f'original d{degree}, signed '+('zero' if zr else 'live')+':',len(units),'native sources,',sum(q.stat().st_size for q in units),'bytes; source-list SHA256',h.hexdigest())
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--emit',type=Path,required=True);p.add_argument('--compare',type=Path);a=p.parse_args()
 gen(a.repo,a.emit,7,False,a.compare)
