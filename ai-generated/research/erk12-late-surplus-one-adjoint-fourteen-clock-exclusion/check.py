"""Exact three-row extension obstruction for every fourteen-clock minimal donor."""
from math import prod
from itertools import combinations
from pathlib import Path
import runpy
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s=d['s'];R,X,q,red=(s[k] for k in ('R','X','rat','red'));Z,O=R.zero,R.one
P=X**2*(X-2)*q(1,4);B=(X-2)*P;K=-X**2*(6*X**2-23*X+21)*q(1,12);k0=K.exquo(X**2)
J=X**3*(3*X**2-15*X+20)*q(1,48);D0=-X*X*q(1,4)-5*X*q(1,4)+q(7,2)
def ev(P,t):return P.compose(X,t)
def vv(c):return q(c,1)
def split(S):
 C=S.exquo(X**2);D2=12*ev(C,2*O);dl=12*ev(C.diff(X),2*O)+D2;D=D2+dl*(X-2);Q=((C-k0*D)*4).exquo((X-2)**2)
 assert B*Q+K*D==S;return Q,D
ga=[(1+j*s['rt15']*q(1,5))*q(1,2) for j in (-1,0,1)];wt=list(map(vv,[5,8,5]));gp=prod(X-r for r in ga).diff(X)
def dom(i,j):
 k=3-i-j;u=X;w=X*ga[j].exquo(ga[i]);b=X*ga[k].exquo(ga[i])
 kw=(wt[i]*ev(gp,ga[i])).exquo(wt[j]*ev(gp,ga[j]));kb=(wt[i]*ev(gp,ga[i])).exquo(wt[k]*ev(gp,ga[k]))
 dw=w-2;db=b-2;den=dw*db;vw=kw*B*db;vb=kb*B*dw
 hw=ev(J,w)*den+ev(D0,w)*vw
 hb=-(wt[i]*K*den+wt[j]*hw).exquo(wt[k])
 de=kw*B-ev(B,w);de2=kb*B-ev(B,b)
 kl=q(4,5)*(hb-ev(J,b)*den-ev(D0,b)*vb)
 return ((w,vw,hw,de),(b,vb,hb,de2),den,kl)
def cross(A,B):return A[0]*B[1]-A[1]*B[0]
def rt(A):
 a,b,c=A;return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def polylift(S,row,den):
 z,v,h,d=row;Q,D=split(S)
 return ev(S,z)*den+d*den*ev(Q,z)+(h-den*ev(K,z))*ev(D,z)
def cols(dm,phi,pi):
 rw,rb,den,kl=dm;w,vw,hw,de=rw;b,vb,hb,db=rb
 M=X*(X-1)*(X-2)*(X*X-phi*X+pi);N=X*M
 out=[(polylift(N,rw,den),polylift(N,rb,den)*den*de)]
 for op in (0,1,2):
  S=[K,X*B-M*q(1,4),X**5-M][op]
  co=[R(S.get((i,),R.domain.zero)) for i in range(5)];Iq=sum(z*q(1,i+1)*X**(i+1) for i,z in enumerate(co))
  def ext(z,v,h,n):
   return ev(Iq,z)*n+2*co[1]*v+q(4,3)*co[2]*v+co[3]*(2-z)*v+q(4,5)*co[4]*(h-(q(4,3)+z*z-2)*v)+[v,-q(2,3)*v,8*v-z**6*q(1,6)*n][op]
  F=ext(X,P,K,O);fw=[hw,w*(w-2)*vw,w**5*den][op]
  A=ext(w,vw,hw,den)-polylift(F,rw,den);bc=ext(b,vb,hb,den)-polylift(F,rb,den)
  out.append((A,bc*den*de+kl*(fw-den*ev(S,w))))
 return out
def rows(dm):
 def fn(f,g):
  c=cols(dm,f,g);return [cross(c[1],c[k]) for k in [0,2,3]]
 z=fn(0,0);a=fn(1,0);b=fn(0,1)
 rs=[[A-Z,B-Z,Z] for A,B,Z in zip(a,b,z)]
 assert [2*A+3*B+C for A,B,C in rs]==fn(2,3)
 return rs
def test(i,j):
    dm=dom(i,j);rs=rows(dm);D=dm[2];delta=dm[0][3]
    # The early Gaussian is the first normalized nonzero clock.
    assert red(ev(rt(rs),O))
    # Otherwise it is one root of X^2-phi*X+pi, so pi = gamma*phi-gamma^2.
    lin=[[A+X*B,C-X**2*B] for A,B,C in rs]
    minors=[cross(lin[k],lin[l]) for k,l in combinations(range(3),2)]
    assert [m.degree() for m in minors]==[45,45,43]
    guard=X**11*D**6*delta**3
    assert guard.degree()==35
    trim=[m.exquo(guard) for m in minors]
    assert [m.degree() for m in trim]==[10,10,8]
    residues=list(map(red,trim));assert [m.degree() for m in residues]==[10,10,8]
    assert residues[0].gcd(residues[2]).degree()==0
def main():
    for i in range(3):
        for j in range(3):
            if i!=j:test(i,j)
    print('First-clock Gaussian: nonzero three-by-three original-weight determinant at all six orientations.')
    print('Later early Gaussian: all three clock minors have exact degrees 45,45,43; the degree-35 nonvanishing guard divides all in characteristic zero.')
    print('For every orientation the degree-10 and degree-8 residual minors retain full degree and are coprime above 10000019. No scale or free numerical clock survives.')
if __name__=='__main__':main()
