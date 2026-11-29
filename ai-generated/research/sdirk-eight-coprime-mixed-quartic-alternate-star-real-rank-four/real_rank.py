"""Original two-tap alternate star; finite-rank obstruction via the actual fourth graph pivot."""
from pathlib import Path
import os,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction'))
from star_basis import *
from flint import fmpq_poly as Qq
def gt(q):
 dd=q.to_dict();assert all(not(a or b or d or e) for a,b,c,d,e in dd)
 return Qq([dd.get((0,0,j,0,0),0) for j in range(q.degrees()[2]+1)])
def pnorm(q):return q/abs(q.leading_coefficient()) if q else q
def sturm(a,b):
 r=[pnorm(a),pnorm(b%a)]
 while r[-1]:r.append(pnorm(-(r[-2]%r[-1])))
 r.pop();out=[]
 for z in (-1,1):
  signs=[(1 if p.leading_coefficient()>0 else -1)*z**p.degree() for p in r];out.append(sum(x!=y for x,y in zip(signs,signs[1:])))
 return out
def core():
 A,B,H,C,L,Y,E,*_=head();H=ev(H,1,y);hA,hB=ev(H,0,A),ev(H,0,B);x=g-4;n=rv(x**4+30*x*x-40*x+105);d=rv(8*x**4+20*x**3+180*x*x+100*x+220);assert rv(3*n-(3*x**4+10*(3*x-2)**2+275))==0
 (Ea,Et,Pa,Pt,Q5,J,rs),_=geometry('star');hh=g+1;hom=lambda q:rv(sum((op(src(q),2,i)*hh**(4-i) for i in range(5)),O));gap=2*y-3*s+1;alt=rv(n*(s+y)-d);assert rv(hom(Q5)*1120)==rv(gap*alt) and rv(1120*hom(Pa))==-alt and rv(1120*hom(Pt))==-alt
 ds=[]
 for Q in (C,L):
  ell=rv(((B-y)*ev(Q,0,A)*inv(hA)+(y-A)*ev(Q,0,B)*inv(hB))*inv(B-A));ds.append(div(rv(Q-ell*H),E))
 assert rv(8*H)==rv(6-18*y+9*y*y-y**3)
 cop=rv(C.resultant(L,0));assert scalar(cop)==scalar(rv((g+1)**12));print('original adjacent Legendre resultant (U=t+1)',div(cop,rv((g+1)**12)),flush=True)
 for z in ds:assert z.degrees()[0]==2
 cc=[rv(op(z,0,2)*d+op(z,0,1)*n) for z in ds];assert not cc[1]
 f=x**6+15*x**4+40*x**3+135*x*x-600*x-1175;assert scalar(cc[0])==scalar(rv(f))
 ff=Qq([0,1]) # variables for the standalone ordered scalar proof use x=t-4
 F=ff**6+15*ff**4+40*ff**3+135*ff**2-600*ff-1175;N=ff**4+30*ff**2-40*ff+105;D=8*ff**4+20*ff**3+180*ff**2+100*ff+220;R=-3*D**2+36*D*N-72*N**2
 r1=sturm(F,F.derivative());r2=sturm(F,F.derivative()*R);assert r1==[4,2] and r2==[2,4] and F.gcd(R).degree()==0
 print('original two fifth taps factor; L difference zero, C difference proportional to exact shifted sextic',F,flush=True);print('real Sturm/Tarski signed variations',r1,r2,'hence two real roots and two negative discriminants',flush=True)
 return F,N,D,R
if __name__=='__main__':core()
