"""Fixed resonant abscissa: exact all-field root exclusion on the previously free fifth-grade value."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import runpy
from math import prod
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s,p,rat,X=(d[k] for k in ('s','p','ratio','T'))
P=X*X*(X-2)*rat(1,4);B=(X-2)*P;K=-X**2*(6*X**2-23*X+21)*rat(1,12);k0=K//X**2
J=X**3*(3*X**2-15*X+20)*rat(1,48);D0=-X*X*rat(1,4)-5*X*rat(1,4)+rat(7,2)
def lift(S,z,v,h):
 R=S//(X*X);assert R*X*X==S
 D2=12*int(R(2));d=12*int(R.derivative()(2))+D2;D=D2+d*(X-2);Q=(R-k0*D)*4//(X-2)**2
 assert B*Q+K*D==S
 return (int(S(z))+((z-2)*v-int(B(z)))*int(Q(z))+(h-int(K(z)))*int(D(z)))%p
def domains(ga,i,j,hb):
 k=3-i-j;u,w,b=ga[i],ga[j],ga[k];wt=[5,8,5]
 g=prod(X-a for a in ga);cc=wt[i]*(u-2)*int(g.derivative()(u))*int(P(u))%p
 vw=rat(cc,wt[j]*(w-2)*int(g.derivative()(w)));vb=rat(cc,wt[k]*(b-2)*int(g.derivative()(b)))
 hw=(int(J(w))+int(D0(w))*vw)%p
 de=((w-2)*vw-int(B(w)))%p
 if not de:raise ZeroDivisionError('late aligned')
 qw=rat(rat(4,5)*(hb-int(J(b))-int(D0(b))*vb),de)
 return (w,vw,hw),(b,vb,hb),qw
def diff(A,B):return (A[0]*B[1]-A[1]*B[0])%p
def cols(ga,i,j,phi,pi,scale,hb):
 rw,rb,ell=domains(ga,i,j,hb);w,vw,hw=rw;b,vb,hb=rb
 M=X*(X-1)*(X-2)*(X*X-phi*X+pi);N=X*M
 res=[[lift(N,*rw),lift(N,*rb)]]
 for op in (0,1,2):
  S=[K,X*B-M*rat(1,4),X**5-M][op]
  def corr(z,v):return [v,-rat(2,3)*v,8*v-z**6*rat(1,6)][op]
  def ext(z,v,h):
   if isinstance(z,int):inte=int(S.integral()(z))
   else:inte=S.integral()
   return inte+2*int(S[1])*v+rat(4,3)*int(S[2])*v+int(S[3])*(2-z)*v+rat(4,5)*int(S[4])*(h-(rat(4,3)+z*z-2)*v)+corr(z,v)
  F=ext(X,P,K);fw=[hw,w*(w-2)*vw,w**5][op]
  a=(ext(*rw)-lift(F,*rw))%p;c=(ext(*rb)+ell*(fw-int(S(w)))-lift(F,*rb))%p
  res.append([a,c])
 if scale is not None:
  A=scale*X;F=A*(132*A**5-330*A**4+300*A**3-120*A**2+20*A-1)
  FT=2*pi*F+scale*M
  res.append([(2*pi*int(F(r[0]))-lift(FT,*r))%p for r in (rw,rb)])
 return res
def lin(ga,i,j,scale,hb):
 def fun(P,Q):
  F=cols(ga,i,j,P,Q,scale,hb);Y=F[1];return [diff(Y,f) for z,f in enumerate(F) if z!=1]
 b=fun(0,0);x=fun(1,0);y=fun(0,1);rs=[[(a-c)%p,(d-c)%p,c] for a,d,c in zip(x,y,b)]
 assert [(2*A+3*B+C)%p for A,B,C in rs]==fun(2,3)
 return rs

def test(ga,i,j,scale):
    u=ga[i];f0,f1,f2=[lin(ga,i,j,scale,h) for h in (0,1,2)]
    rows=[[a+(b-a)*X for a,b in zip(r0,r1)] for r0,r1 in zip(f0,f1)]
    assert [[int(v(2)) for v in row] for row in rows]==f2
    def det3(rows):
        a,b,c=rows
        return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    if u==1:
        m=[det3(triple) for triple in combinations(rows,3)];assert [v.degree() for v in m]==[3]*4
    else:
        q=[(a+u*b,c-u*u*b) for a,b,c in rows]
        m=[a*d-b*c for (a,b),(c,d) in combinations(q,2)];assert [v.degree() for v in m]==[2]*6
    assert m[0].gcd(m[1]).degree()==0
def main():
    assert (X-2)*(1-rat(2,5))+rat(4,5)*D0==-(X+4)*(X-2)*rat(1,5)
    ct=Counter()
    for ei,e in enumerate(s['roots']):
        ev=int(s['red'](e)[0]);sc=rat(ev,2)
        for ti,t in enumerate(s['roots']):
            tv=int(s['red'](t)[0]);assert (5*ev-4*tv)%p
            ga=[rat(int(s['red'](r)[0]),sc) for r in s['gauss'](t)]
            assert len(set([0,2,*ga]))==5 and ((ei==ti)==(1 in ga))
            for i in range(3):
                if 1 in ga and ga[i]!=1:continue
                for j in range(3):
                    if i!=j:
                        test(ga,i,j,sc);ct[ga[i]==1]+=1
    assert ct=={True:10,False:120}
    print('All 25 fixed interior/donor pairs verified, including exact role of the 5 own-donor pairs. An early changed exceptional chi would require w=-4.')
    print('The last Gaussian fifth-grade value is unrestricted: two cubic minors retain degree and are coprime on 10 cases, two quadratic minors on 120 cases.')
if __name__=='__main__':main()
