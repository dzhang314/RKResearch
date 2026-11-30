"""Two genuine bivariate clock parents from W0,W1,W2,W4,W5 only. No differentiated row is built."""
from pathlib import Path
from functools import lru_cache
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'sdirk-eight-silent-eighth-arithmetic-original-fifth-bound'))
import fifth_primary as f
from fifth_graph import invc,ley
from itertools import combinations
from flint import fmpq as Q
@lru_cache(None)
def physical():
 rd=f.rd; (ea,et,pa,pt,Q5,J,rs),(A,B,_,ha,hb,H,D,*_)=f.geometry('arithmetic');g,s,y,z=f.gg,f.ss,f.yy,f.rr;a,b,q,at=(g*A,g*B,g*s,g*y);x=1-g;c=x-g*f.uu
 E3=rd((y-A)*(y-B)*(y-s));H5=rd(J*f.Az(H,4,y)-E3*rs);base=rd(g*g*(B-A)*(s-A)*(s-B));delta=rd(base*H);V=(a,b,q,x);W4,Q_=f.fifth();assert Q5==Q_
 M,HH,_,_=f.pencil('arithmetic');gu=[g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H,D,y-A,y-B,y-s,x-at,c-at,z]
 pp=lambda it:__import__('functools').reduce(lambda a,b:rd(a*b),it,f.iY)
 def van(vals):return pp(y-x for x,y in combinations(vals,2))
 def det(a,b,c):return rd(sum((rd(a[i]*b[(i+1)%3]-a[(i+1)%3]*b[i])*c[(i+2)%3] for i in range(3)),f.zY))
 def cut(f0,ex):
  for a0,n in zip(gu,ex):
   if n:f0=f.div6(f0,rd(a0**n))
  return f0
 h=cut(f.lift(HH),(4,2,2,1,1,1,1,1,1));assert h.degrees()[2:]==(20,3,17,0);v4=van(V);W5=[]
 for n in range(3):
  def S(e):return rd(e*ley(f.L4,e)) if n==0 else -ley(f.L4,e) if n==1 else ley(f.L3,e)
  def F(e):return rd((s-B)*H*invc(ha)*S(a)*(e-b)*(e-q)-(s-A)*H*invc(hb)*S(b)*(e-a)*(e-q)+(B-A)*S(q)*(e-a)*(e-b))
  vals=(rd(delta**2*invc(ha)**2*S(a)),rd(delta**2*invc(hb)**2*S(b)),rd(base**2*S(q)),rd(z*F(x)));R=f.zY
  for i,e in enumerate(V):
   other=[j for l,j in enumerate(V) if l!=i];R-=(-1)**(3-i)*van(other)*pp(at-j for j in other)*vals[i]*ley(f.L4,e)
  W5.append(rd(v4*delta*J*F(at)*ley(f.L4,at)+H5*rd(R)))
 W0,W1=[[f.lift(a0) for a0 in w0] for w0 in M[:2]];C=f.red((f.s-2+2*f.t)*(f.s**2-(6+8*f.t)*f.s+Q(237,17)+Q(380,17)*f.t));out=[]
 for name,F0,e0,e1,nd,nc,gr in [
  ('014',det(W0,W1,W4),(3,1,1,0,0,0,0,0,0,0,0,1,1,1),(7,6,6,1,1,1,1,1,1,4),4,3,(140,41)),
  ('045',det(W0,W4,W5),(9,3,3,1,1,0,0,1,0,1,0,2,2,2,1),(8,6,6,1,1,0,0,1,0,2,1),6,4,(176,68))]:
  ff=cut(F0,e0);Z=cut(f.sy6(h,ff),e1);A0=f.qres(Q5,Z);q0=f.divK(A0,f.red(f.shrink(D)**nd));v0=f.divK(q0,f.red(C**nc));assert v0.degrees()[2:]==(gr[0],0,gr[1]);print('actual rows',name,'with (z,y) and compensated (gamma,s) grades',ff.degrees()[2:],Z.degrees()[2:],q0.degrees()[2:],nc,v0.degrees()[2:],flush=True);out.append(v0)
 return out
@lru_cache(None)
def fixed():
 rd=f.rd;g,s,y=f.gg,f.ss,f.yy;(E,F,PA,PT,q,J,rs),(A,B,m,ha,hb,H,D,RA,RT,l,AA,TT)=f.geometry('arithmetic');h3=f.cz(H,4,3);c3=rd(J*h3-rs);la1=rd(m*ha*invc(hb)*invc(rd(B-A)));t2=rd(A**3+A-1-A**4/4);t3=rd(B**3+B-1-m+m*A**3-B**4/4);lt1=rd((t3*invc(hb)-t2*invc(ha))*invc(rd(B-A)));M=rd(J*RA-c3*RT);xi=rd(J*rd(M*g**4-D*c3/4)+c3*rd(-M*f.cz(l,5,1)+D*J*la1-D*c3*lt1));C=f.shrink(rd((s-2+2*f.tt)*(s*s-(6+8*f.tt)*s+Q(237,17)+Q(380,17)*f.tt)));sy=lambda a,b:f.shrink(rd(a.resultant(b,5)));cs=[f.shrink(f.cz(q,5,i)) for i in range(3)];out=[('q0',cs[0]),('q1',cs[1]),('q2',cs[2]),('disp',f.red(cs[1]**2-4*cs[0]*cs[2])),('slopeA',sy(E,PA)),('slopeT',sy(F,PT)),('cubic',f.divK(sy(q,c3),C)),('A4',f.shrink(RA)),('T4',f.shrink(RT)),('sixth',f.divK(sy(q,xi),f.red(C*C)))];print('genuine fixed cuts, original (gamma,s) grades',[(n0,(k.degrees()[2],k.degrees()[4])) for n0,k in out],flush=True);return out
