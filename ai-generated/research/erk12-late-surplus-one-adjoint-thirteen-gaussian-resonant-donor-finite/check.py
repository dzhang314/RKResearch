"""Exact-at-a-place tests of the five possible half clocks and witnesses for generic nonzero eliminants."""
from collections import Counter
import hashlib,itertools,runpy
from pathlib import Path
old=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/check.py'))
s,p,X,ratio,dot=old['s'],old['p'],old['X'],old['ratio'],old['dot']
one=X**0;zero=0*X
perms=[(pr,(-1)**sum(j>k for i,j in enumerate(pr) for k in pr[i+1:])) for pr in itertools.permutations(range(4))]
def det4(m):return sum((sg*m[0][pr[0]]*m[1][pr[1]]*m[2][pr[2]]*m[3][pr[3]] for pr,sg in perms),zero)
def cof(m):return [(-1)**i*det4([r[:i]+r[i+1:] for r in m]) for i in range(5)]
def pairing(a,b):return sum((u*v for u,v in zip(a,b)),0)
def calc(tn,ss,xx,other,weights,evs,same):
 if same:
  xs=[other[0],2,1,xx,other[1]]
  oo=[weights[1],weights[0],0,0,weights[2]]
  g=[one,zero,zero,X,-ratio(weights[1],weights[2])*one]
 else:
  xs=[1,2,xx,*other]
  oo=[0,weights[0],0,weights[1],weights[2]]
  g=[one*ratio(1-xx,4),zero,zero,X,-ratio(weights[1],weights[2])*X]
 assert len(set([0,*xs]))==6
 den=xx*(xx-1)*(xx-2)*(xx-other[0])*(xx-other[1])%p;assert den
 F=lambda u:u*(132*u**5-330*u**4+300*u**3-120*u**2+20*u-1)%p
 omega=[v*one for v in oo]
 # Degree-five cardinal interpolation: U(0)=0.
 LP=[]
 for a in xs:
  q=X*ratio(1,a)
  for b in xs:
   if b!=a:q=q*(X-b)*ratio(1,a-b)
  assert [int(q(v)) for v in xs]==[int(a==v) for v in xs]
  LP.append(q)
 J=[[int(q.integral()(x)) for q in LP] for x in xs]
 m=[g,[z*v for z,v in zip(xs,g)],[F(z*ss%p)*one for z in xs],[den*pairing(row,g) for row in J]]
 ell=cof(m)
 N=[ell,[x*w for x,w in zip(xs,ell)],[den*pairing(ell,col) for col in zip(*J)],omega]
 ev=[int(q(tn)) for q in LP]
 for yy in evs:
  iy=[int(q.integral()(yy)) for q in LP]
  rho=[den**2*(z*pairing(iy,g)-u*pairing(ev,g)) for z,u in zip(ev,iy)]
  Q=[*N,rho]
  assert all(not pairing(r,g) for r in Q)
  fs=[det4([Q[j][1:] for j in comb]) for comb in itertools.combinations(range(5),4)]
  if not same:
   assert all(not (w%(X**2)) for w in fs)
   fs=[w//(X**2) for w in fs]
  d0,d1=(5,6) if same else (6,7)
  assert fs[0].degree()==d0 and all(f.degree()<=d1 for f in fs[1:])
  gg=fs[0]
  for f in fs[1:]:gg=gg.gcd(f)
  assert gg.degree()==0
  for j in range(3*d0+1):
   q=fs[1]+j*fs[2]+j*j*fs[3]+j**3*fs[4]
   if fs[0].gcd(q).degree()==0:break
  else:raise AssertionError('no bounded Sylvester witness')
  yield j
def main():
 r=lambda x:int(s['red'](x)[0]);ct=Counter();digest=hashlib.sha256()
 for t0 in s['roots']:
  t=r(t0);G=list(map(r,s['gauss'](t0)));weights=(5,8,5)
  for j,e in enumerate(G):
   ss=ratio(e,2);tn=ratio(t,ss);idx=[k for k in range(3) if k!=j];os=[ratio(G[k],ss) for k in idx]
   evs=[ratio(r(v),ss) for v in s['fixed'][1:] if r(v)!=t];assert len(evs)==5
   for u in s['roots']:
    xx=ratio(1-ratio(r(u),2),ss)
    for same in (False,True):
     vv=list(calc(tn,ss,xx,os,[weights[j]]+[weights[k] for k in idx],evs,same))
     assert len(vv)==5;ct[same]+=len(vv)
     digest.update(f'{t} {j} {xx} {same} {vv}\n'.encode())
 assert ct=={False:375,True:375}
 print('Both secondary-fibre layouts: 375 distinct-donor/half/second-fixed comparisons each; all selected half clocks excluded.')
 print('375 saturated degree-six tests (u nonzero) and 375 unsaturated degree-five tests (u arbitrary) give a unit gcd.')
 print('750 bounded Bezout-combination witnesses for a nonzero generic one-variable clock eliminant:',digest.hexdigest())
if __name__=='__main__':main()
