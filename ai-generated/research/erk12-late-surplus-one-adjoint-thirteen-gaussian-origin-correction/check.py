"""Original scalar marker and primitive identities at four fixed normalized labels."""
from pathlib import Path
import runpy,itertools
from collections import Counter
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s,p,q,Z,solve=(d[k] for k in ('s','p','ratio','T','solve'))
def calc(G,eidx,aidx,selector):
 ww=(5,8,5);e=G[eidx];ss=q(e,selector);bidx=3-eidx-aidx;a=q(G[aidx],ss);b=q(G[bidx],ss)
 P=Z*Z*(Z-2)*q(1,4);B=(Z-2)*P;K=-Z**2*(6*Z**2-23*Z+21)*q(1,12)
 J=Z**3*(3*Z**2-15*Z+20)*q(1,48);D0=-Z**2*q(1,4)-5*Z*q(1,4)+q(7,2)
 F=ss*Z*(132*(ss*Z)**5-330*(ss*Z)**4+300*(ss*Z)**3-120*(ss*Z)**2+20*(ss*Z)-1)
 S=Z*B;ga=int(S(a));gb=q(-ww[aidx]*ga-ww[eidx]*int(S(selector)),ww[bidx]);v=q(gb,b*(b-2));Dgb=(gb-int(S(b)))%p;assert Dgb
 for early in [True,False]:
  beta=q(7,4) if early else q(-(ww[eidx]*int(K(selector))+ww[aidx]*int(K(a))+ww[bidx]*(int(J(b))+int(D0(b))*v)),ww[eidx]*int(B(selector))+ww[aidx]*int(B(a))+ww[bidx]*(b-2)*v)
  T=K+beta*B;psib=q(-(ww[eidx]*int(T(selector))+ww[aidx]*int(T(a))),ww[bidx]);Dpb=(psib-int(T(b)))%p
  xs=[1,2,a,b];gov=[int(S(1)),0,ga,gb];ps=[int(T(y)) for y in xs[:3]]+[psib];mat=[[g,g*x,y,x*y]for x,g,y in zip(xs,gov,ps)]
  def pred(vs):
   A,Bv,C,D=solve(mat,vs)
   return (A+Bv*Z)*S+(C+D*Z)*T
  Rm=F-pred([int(F(y)) for y in xs])
  den=Z*(Z-1)*(Z-2)*(Z-a)
  M0=den*q(1,int(den(b)));ims=[]
  for base,dd in [(S,Dgb),(T,Dpb)]:
   # (b-x)*T_u(z;x)=b*base+dd*z*M0 +x*(-base-dd*M0)
   t0=(b*base+dd*Z*M0).integral();t1=(-base-dd*M0).integral()
   t0=t0-pred([int(t0(y)) for y in xs]);t1=t1-pred([int(t1(y)) for y in xs])
   ims.append(t0+Z*t1)
  fs=[Rm,*ims]
  assert all(not (f%den) for f in fs)
  fs=[f//den for f in fs];gg=fs[0].gcd(fs[1]).gcd(fs[2])
  yield tuple(f.degree()for f in fs),gg,early
def main():
 r=lambda x:int(s['red'](x)[0]);ct=Counter();gs=Counter()
 for tt in s['roots']:
  G=list(map(r,s['gauss'](tt)))
  for e,a in itertools.permutations(range(3),2):
   for selector in [2,1]:
    if selector==1 and e==1:continue
    for ds,gg,early in calc(G,e,a,selector):
     ct[(selector,ds)]+=1;gs[str(gg)]+=1
 assert ct=={(2,(2,3,3)):60,(1,(2,3,3)):40} and gs=={'1':100}
 print('All 60 Gaussian-e and 40 Gaussian-s origin assignments have unit interpolation determinants, using v_b=g_b/[b(b-2)].')
 print('In every case the endpoint-marker quadratic has full degree and is jointly coprime to the two primitive cubics.')
if __name__=='__main__':main()
