"""Clock quadratic and original endpoint-marker nonvanishing at every residual root."""
from pathlib import Path
import itertools,runpy
from collections import Counter
from flint import fq_default_ctx,fq_default_poly_ctx
s=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/check.py'))['s']
p=s['p'];C=fq_default_ctx(p,2,'i');R=fq_default_poly_ctx(C);Z=R.gen();o=C(0);one=C(1)
def integrate(Q):return R([o]+[Q[j]/(j+1) for j in range(Q.degree()+1)])
def dot(A,B):return sum((u*v for u,v in zip(A,B)),o)
def cardinal(xs):
 L=[]
 for a in xs:
  q=Z/a
  for b in xs:
   if b!=a:q=q*(Z-b)/(a-b)
  L.append(q)
 return L
def interp(vals):
 Y=list(vals);out=R.zero();v=R.one()
 for j in range(len(vals)):
  out+=Y[0]*v
  Y=[(Y[i+1]-Y[i])/(j+1) for i in range(len(Y)-1)];v=v*(Z-j)
 return out
perm=[(pi,(-1)**sum(x>y for i,x in enumerate(pi)for y in pi[i+1:])) for pi in itertools.permutations(range(4))]
def det4(m):
 return sum((sg*m[0][pi[0]]*m[1][pi[1]]*m[2][pi[2]]*m[3][pi[3]] for pi,sg in perm),o)
def cofactor(m):return [(-1)**j*det4([r[:j]+r[j+1:]for r in m]) for j in range(5)]
def core(G,eidx,aidx,yphys,ct):
 wt=(5,8,5);bidx=3-eidx-aidx;ss=G[eidx]/2;a=G[aidx]/ss;b=G[bidx]/ss;y=yphys/ss;eW,aW,bW=[C(wt[i])for i in (eidx,aidx,bidx)]
 B=Z**2*(Z-2)**2/4;J=Z**3*(3*Z**2-15*Z+20)/48
 mm=Z*(Z-1)*(Z-2)*(Z-a);ql=mm/mm(b)
 F=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)
 def setup(h):
  k=J-5*(Z-h)*B/4;ka=k(a);kb=-(eW/3+aW*ka)/bW;db=kb-k(b)
  ii=integrate((b-h)*k+db*ql*(Z-h))
  return k,kb,ii
 P=interp([setup(C(j))[2](y) for j in range(3)]);ct[('deg',P.degree())]+=1
 for h,mult in P.roots():
  ct['root']+=1
  if h in (o,one,C(2),a,b):
   ct[('guard',next(j for j,x in enumerate((o,one,C(2),a,b)) if h==x))]+=1
   continue
  xs=[one,C(2),h,a,b];LP=cardinal(xs);w=[integrate(Q)(y) for Q in LP]
  k,kb,ii=setup(h);g1=(1-h)*B(1);slope=w[3]-aW*w[4]/bW
  if slope==o: ct[('zero slope',w[0]==o)]+=1;continue
  u=-w[0]*g1/slope
  if u==o:ct['u0']+=1;continue
  g=[g1,o,o,u,-u*aW/bW];kk=[k(z) for z in xs];kk[-1]=kb
  v=cofactor([g,[z*v for z,v in zip(xs,g)],kk,[z*v for z,v in zip(xs,kk)]])
  m=[F(ss*z) for z in xs];re=dot(v,m)
  ct[('nonzero',re!=o)]+=1
def main():
 ct=Counter();r=lambda x:C(int(s['red'](x)[0]))
 for tt in s['roots']:
  G=list(map(r,s['gauss'](tt)));t=r(tt)
  for e,a in itertools.permutations(range(3),2):
   for y in map(r,s['fixed'][1:]):
    if y!=t:core(G,e,a,y,ct)
 assert ct=={('deg',2):150,'root':300,('nonzero',True):300}
 print('All 150 fixed-clock alternatives preserve the quadratic degree and give two distinct roots at the common extending place.')
 print('All 300 roots have unit Lagrange/amplitude denominators and nonzero original fixed-marker determinant.')
if __name__=='__main__':main()
