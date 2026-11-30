"""Genuine repeated-gap terminal test at the exceptional c=0 fourth clocks, including all residue factors."""
from fixed_section import *
from flint import nmod_mpoly_ctx
def check(p):
 out={}
 for n,V,m,q0,q1,f,W,S,T in exceptional():
  R=nmod_mpoly_ctx.get(('u','s','t'),p);u,s,t=R.gens()
  def coeff(z):
   d={}
   for (i,j,k,l,v),b in z.to_dict().items():
    assert not (i or j or v);k1=(0,k,l);d[k1]=(d.get(k1,0)+int(b.p)*pow(int(b.q),-1,p))%p
   return R.from_dict(d)
  nn=coeff(m);assert nn.degrees()[1]==n.degree();rd=lambda z:z%nn;a=coeff(q0);b=coeff(q1);phi=u**3-4*u*u-u+2
  def yy(z,at):
   d=z.degrees()[1];out=R.constant(0)
   for k in range(d+1):
    ca=R.constant(0);row=coef(z,1,k)
    for j in range(row.degrees()[0]+1):ca=rd(ca+rd(coeff(coef(row,0,j))*at**j))
    out=rd(out+rd(ca*rd((-a)**k)*rd(b**(d-k))))
   return out
  w=yy(W,t-u);kt=1+2*u-u*u;h=rd(2*yy(S,t-u)*yy(T,t)-kt*yy(S,t)*yy(T,t-u))
  def co(z,i,j):return R.from_dict({tuple(y if k!=i else 0 for k,y in enumerate(ex)):c for ex,c in z.to_dict().items() if ex[i]==j})
  fl=coeff(f);assert co(fl,2,36)==1;ws=[syl(phi,e,rd,co,0) for e in (w,h)]
  qs=[nn.resultant(fl.resultant(z,2),1) for z in ws];assert all(q.degrees()[i]<=0 for q in qs for i in range(3))
  vals=[int(q.to_dict().get((0,0,0),0)) for q in qs];print('actual original exceptional fourth, full fourth/terminal, independent genuine gap norms',p,n.degree(),[z.degrees()[2] for z in ws],vals,flush=True)
  assert any(vals);out[n.degree()]=vals
 return out
if __name__=='__main__':
 for p in (65537,65521,12289):check(p)
