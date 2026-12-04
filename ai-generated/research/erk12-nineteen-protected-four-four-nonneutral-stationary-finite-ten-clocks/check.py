from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/
        'erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion'))
from ring import *

def run(e0,a0,mu,case,tmod,sample):
 X=configure(tmod);a=E(a0);mun=[E(z) for z in mu];rawp=P(monic(mu));free=E(sample)
 if case=='a-at-three':
  t=a;missing=free;scale=rawp(missing)/((missing/t)**2*(2-missing/t));p=rawp/scale
  full=(p-(X/t)**2*(2-X/t)).mon();D2=full.idiv(X-missing)
 else:
  t=free;z=E(T);p=rawp/rawp(t);D2=(X-t)*(X-z)
 sig=2*t;s=a/t;v=s**2*(2-s);Pa=p(a);R=p(sig);D3=(X-sig)*D2
 assert v-Pa; (v-Pa).inv()
 Q=D2(t*X).mon();psi2=-(4+R)/(3*R)
 q2=Q(E(2));b1=(-3*psi2-2-Dj(Q)(E(2))/q2)/q2
 ua=-v*Q(s)*(1/q2+(s-2)*b1)/(3*(2-s))
 hsig=-E(4)/3
 ds=[];qarr=[];bs=[];fs=[];hs=[]
 def hr(f):return interp([(r,f(r)/D3(r)) for r in mun])
 for i in range(4):
  n=D3*X**i if i<3 else P()
  beta=E(int(i==3))
  q=interp([(E(0),n(E(0))/p(E(0))),(a,(n(a)+beta*ua)/(Pa-v)),(sig,beta*hsig/R)])
  ph=n-p*q;f=Ji(ph)
  ds.append(n);qarr.append(q);bs.append(beta);fs.append(f);hs.append(hr(f))
 D=X**2*(X-sig)**2;F0=Ji(D);F2=Ji(F0);fh=hr(F2);hh0=hr(F0)
 # double canonical pair determinant directly in input parameter
 m=[[f(r) for r in mun] for f in [F2,fs[3]]]
 cr=[m[0][(i+1)%3]*m[1][(i+2)%3]-m[0][(i+2)%3]*m[1][(i+1)%3] for i in range(3)]
 outs=[sum((c*f(r) for c,r in zip(cr,mun)),E(0)) for f in fs[:3]]
 ca=outs[1]**2-outs[0]*outs[2];ca.inv()
 # r8: unique raw amplitude and ratio
 l0=(D3(a)*hh0(a)-F0(a))/Pa
 v2=(Pa-v)*F0(a)/(F0(a)+v*l0);ratio=(F0(a)+v2*l0)/(F0(a)+v*l0)
 Xi=D3(a)*hh0(a)/F0(a)
 raw=[n(a)+(v2-Pa)*q(a)+ratio*ua*b for n,q,b in zip(ds,qarr,bs)]
 H=[h+p*((Xi*f(a)/D3(a)-h(a))/Pa) for f,h in zip(fs,hs)]
 H2=fh+p*((Xi*F2(a)/D3(a)-fh(a))/Pa)
 mins=det2(H,raw);A=P()
 for i,e in enumerate(mins):A+=e*(2**i)
 # r9: two numerator polynomial tests
 def aa(f,h):return (p*h(a)-Pa*h).idiv(X-a)
 dh=aa(F2,fh)
 rows=[F2(a)*aa(f,h)-f(a)*dh for f,h in zip(fs,hs)]
 C=rows[3];B=(rows[1]-X*rows[0])+2*(rows[2]-X**2*rows[0])
 H2.c[-1].inv();C.c[-1].inv()
 return H2.d(),A.d(),H2.gcd(A).d(),C.d(),B.d(),C.gcd(B).d()
if __name__=='__main__':
 for ie,ia in permutations(range(5),2):
  e,a=roots[ie],roots[ia];mu=[z for z in roots if z!=e and z!=a];p=P0(monic(mu));t=K(-1)
  Q,r=(p/p(t)-(T/t)**2*(2-T/t)).div(T-t);assert not r and Q.degree()==2
  for case,md in [('a-at-three',T-1),('a-at-six-or-seven',Q)]:
   rr=run(e,a,mu,case,md,t)
   assert rr==(3,3,0,2,4,0)
   print(f'earlier={ie}, later={ia}, {case}: nonzero two-canonical gate; raw eighth gcd 1 at degrees 3/3; raw ninth gcd 1 at degrees 2/4.',flush=True)
 print('PASS all 40 curve/orientation checks, including both quadratic sheets.')
