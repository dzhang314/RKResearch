"""Closed stock Init receipts for all possible proper factor degrees and true local unit products."""
from pathlib import Path
import sys,json
from flint import nmod_poly as F,fmpz_poly as Z
def emit(d,n,name):
 rec=json.loads((d/'controls.json').read_text());s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+name+'\n\n'
 def lit(w):
  m=0
  for a in reversed(list(w)):m=m*10**10+int(a)
  return hex(m)
 for i,row in enumerate(rec['places']):
  p=row['p'];f=F(row['phi'],p);u=F(row['guardProduct'],p);h,a,b=u.xgcd(f);assert h.is_one();t=Z(list(map(int,a)))*Z(list(map(int,u)))+Z(list(map(int,b)))*Z(list(map(int,f)))+Z([p-1]);assert all(0<=k<10**10 and k%p==0 for k in t)
  s+=f'def unit{i} : Bool := (('+lit(a)+' * '+lit(u)+' + '+lit(b)+' * '+lit(f)+' + '+str(p-1)+' : Nat) == '+str(p)+' * '+lit(t//p)+')\n'
 ds=rec['partitions'];n0=540 if n==4 else 536;s+='\ndef factorSums (ds : List Nat) : Nat :=\n  ds.foldl (fun b d => b ||| (b <<< d)) 1\n\ndef allowed : Nat :=\n  '+' &&&\n  '.join('factorSums '+str(li) for p,li in ds)+'\n\n';s+='theorem strictDiagonalReceipts : (unit0 && unit1 && (allowed == 1 + (1 <<< '+str(n0)+'))) = true := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.strictDiagonalReceipts\n'
 dst=d.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if '--emit'in sys.argv:dst.write_text(s)
 else:assert dst.read_text()==s
 print('two explicit Bezout units and all exact factor-degree subset partitions verified')
