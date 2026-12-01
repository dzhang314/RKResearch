"""Emit small stock Init no-carry residue-divisor certificates; shape and RK implications are external."""
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as F
def kernel(D,n,title,jobs,emit):
 names=[];s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\n';base=10**10
 def pack(a):
  m=0
  for h in reversed(list(a)):m=m*base+int(h)
  return '0x'+format(m,'x')
 for p,f,w in jobs:
  F0,W=F(f,p),F(w,p);h,a,b=W.xgcd(F0);assert h.is_one();minus=-h
  co=Z(list(map(int,a)))*Z(list(map(int,W)))+Z(list(map(int,b)))*Z(list(map(int,F0)))+Z(list(map(int,minus)));assert all(t%p==0 and 0<=t<base for t in co)
  nm='residue'+str(len(names));names.append(nm);s+='def '+nm+' : Bool :=\n  (('+pack(a)+' * '+pack(W)+' + '+pack(b)+' * '+pack(F0)+' + '+pack(minus)+' : Nat) == '+str(p)+' * '+pack(co//p)+')\n\n'
 s+='theorem '+title+' : ('+' &&\n    '.join(names)+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.'+title+'\n'
 dst=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if emit:dst.write_text(s)
 else:assert dst.read_text()==s
 print('stock explicit polynomial Bezout units:',len(jobs))
