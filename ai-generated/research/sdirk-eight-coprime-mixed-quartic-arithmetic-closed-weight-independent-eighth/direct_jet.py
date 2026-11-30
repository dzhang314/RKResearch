"""Independent projective residue jet dimensions from the raw fifth resultants; not a replacement for original-field lifting."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-coprime-mixed-quartic-arithmetic-regular-weight-independent-eighth'))
from actual import *
from flint import nmod_mpoly_ctx
from math import comb
def source(p,v,u):
 Q,S,T,W,D,c,g,fl,fc,hn,hs,jg,A,B=actual();Z=nmod_mpoly_ctx.get(('Y','s','t'),p);y,s,t=Z.gens()
 def r(z,w=None):
  d={}
  for (x,a,b,j,k),v0 in z.to_dict().items():
   z0=int(v0.p)*pow(int(v0.q),-1,p)*pow(v,k,p)%p
   for i in range(x+1):
    h=(a,b,j+i);d[h]=(d.get(h,0)+z0*comb(x,i)*pow(w or 0,x-i,p))%p
  return Z.from_dict(d)
 q,c0,g0=map(r,(Q,c,g));w0,wc=r(W,0),r(W,-u);h=2*r(S,-u)*r(T,0)-(1+2*u-u*u)*r(S,0)*r(T,-u)
 RR=[]
 for j,z in enumerate([w0,wc,h]):
  div0=c0**(3 if j<2 else 2)*g0**(2 if j<2 else 0);w,d=divmod(q.resultant(z,0),div0);assert d.is_zero();RR.append(w)
 def ps(z):
  a=z.to_dict();assert all(not i and not j for i,s,j in a);return M([int(a.get((0,j,0),0)) for j in range(z.degrees()[1]+1)],p)
 tv=[coef(z,3,4) for z in [g,coef(fl,1,3)]];guard0=scontent(coef(fl,1,3));return RR,[ps(r(z)) for z in (tv[0],guard0,hs)],q,r(fc),r(fl)
def ht(p,v,u):
 xx,sc,Q,F,L=source(p,v,u);fp=fmpz_mod_poly_ctx(p);lin=M([0,1],p)
 def Kfield(g):
  K=fq_default_ctx(modulus=fp(list(map(int,g.coeffs()))));P=fq_default_poly_ctx(K);s=K.gen() if g.degree()>1 else K(-int(g[0]));return K,P,s
 for sk,fs in [(0,sc[0]),(1,sc[1]),(2,sc[2]),(3,lin)]:
  total=0
  for f,_ in fs.factor()[1]:
   total+=f.degree()
   K,P,s=Kfield(f)
   ds=[(z,z.degrees()[1],z.degrees()[2]) for z in xx]
   def tensor(z,ms,mt,i,j,rev=False):
    da=[K.zero() for l in range(mt+1)];s0=s if sk!=3 else K.zero()
    for (_,a,b),k in z.to_dict().items():
     a0=a if sk!=3 else ms-a;a1=mt-b if rev else b
     if a0>=i and a1>=j:da[a1-j]+=K(int(k)*comb(a0,i)*comb(a1,j)%p)*s0**(a0-i)
    return P(da)
   rows=[tensor(*d,0,0) for d in ds];g=rows[0].gcd(rows[1]).gcd(rows[2]);print('projective fourth, finite common t field, row degrees',sk,f.degree(),[z.degree() for z in rows],g.degree(),[(w.degree(),k) for w,k in g.factor()[1]],flush=True)
   assert g.degree()==(0,8,12,8)[sk]
   for w,m in g.factor()[1]:
    dg=[[] for _ in range(3)]
    for id,d in enumerate(ds):
     for n in range(5):
      if any(not (tensor(*d,i,n-i)%w).is_zero() for i in range(n+1)):dg[id]=n;break
    assert m==(None,2,1,2)[sk] and dg==[None,[2,2,2],[2,2,1],[3,3,2]][sk]
    print('finite height orders',sk,f.degree(),w.degree(),m,dg,flush=True)
   if not all(z.degree()<d[2] for z,d in zip(rows,ds)):continue
   for i,j in ((0,1),(0,2),(1,2)):
    for N in (7,):
     mons=[(i,n-i) for n in range(N) for i in range(n+1)];dim=len(mons)
     gen=[{(a,b):tensor(*ds[k],a,b,True)[0] for a,b in mons} for k in (i,j)];piv={}
     for z in gen:
      for x,y in mons:
       arr=[z.get((a-x,b-y),K.zero()) for a,b in mons]
       for k in range(dim):
        w=arr[k]
        if w.is_zero():continue
        if k not in piv:
         w0=1/w;piv[k]=[w0*a for a in arr];break
        arr=[a-w*b for a,b in zip(arr,piv[k])]
       # manual enumeration rather than iterator after arr reassignment
     assert sk==0 and dim-len(piv)==(10 if (i,j)==(0,1) else 13)
     print('direct residue m^7 contact dimension',sk,f.degree(),(i,j),N,dim-len(piv),flush=True)
  assert total==(2,2,3,1)[sk]
if __name__=='__main__':ht(998244353,116195171,774263163)
