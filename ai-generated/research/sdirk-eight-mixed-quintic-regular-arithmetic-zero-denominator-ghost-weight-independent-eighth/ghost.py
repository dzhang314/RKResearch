"""Exact ordered zero-polynomial competitor, rational norm, real Sturm count, and ratio minors."""
from pathlib import Path
from functools import lru_cache,reduce
from itertools import combinations
from flint import fmpq_poly as QP,nmod_poly as NP
from hashlib import sha256
import sys
here=Path(__file__).resolve().parent;prev=here.parent/'sdirk-eight-mixed-quintic-regular-arithmetic-free-head-weight-independent-eighth';sys.path.insert(0,str(prev))
from parents import f,ley,invc,Q
from fifth_graph import qmon
@lru_cache(None)
def ordered():
 q=f.geometry('arithmetic')[0][4];A,B=f.geometry('arithmetic')[1][:2];g,s,y=f.gg,f.ss,f.yy;L=lambda X:ley(f.L4,f.rd(g*X));C=lambda X:ley(f.L3,f.rd(g*X));La,Lb,Ca,Cb=L(A),L(B),C(A),C(B);de=f.rd((B-A)*La*Lb);Pw=f.rd((y-B)*Ca*Lb-(y-A)*Cb*La);js=qmon(f.rd(Pw*L(y)+de*C(y)),f.rd((y-A)*(y-B)),5);a0=js;pw=0
 while (js%g).is_zero():js=js//g;pw+=1
 assert js*g**pw==a0;a=f.Az(js,5,s);z=qmon(f.rd(js-a),y-s,5);n=f.rd(q.resultant(z,5));rho=f.shrink(f.rd(a.resultant(n,4)));norm=f.red(rho*f.sign_t(rho));ds=norm.to_dict();rr=QP([ds.get((0,0,i,0,0),0) for i in range(norm.degrees()[2]+1)]);c,ff=rr.factor();bz=QP([c]);roots={}
 for q0,e in ff:bz*=q0**e;roots[q0.degree()]=(q0,e)
 assert bz==rr and sorted((k,e) for k,(q0,e) in roots.items())==[(1,36),(12,4),(180,1)] and roots[1][0]==QP([0,1]);h=roots[180][0].numer();seq=[h,h.derivative()]
 while True:
  w=-(QP(seq[-2])%QP(seq[-1]));
  if w.is_zero():break
  t=w.numer();seq.append(t//t.content())
 sign=lambda a:1 if a>0 else -1;var=lambda a:sum(v!=x for v,x in zip(a,a[1:]));counts=[var([sign(q0.leading_coefficient())*((-1)**q0.degree() if d<0 else 1) if d else sign(q0[0]) for q0 in seq if d or q0[0]]) for d in (-1,0,1)];assert len(seq)==181 and counts==[133,127,47];print('original ordered cubic gamma pad',pw,'input and output grades',js.degrees()[2:],z.degrees()[2:],n.degrees()[2:],rho.degrees()[2:],'norm 264=36+4*12+180; original Sturm',counts,'6 negative and 80 positive',flush=True);return q,a,z,n,rho,h

def fv(z,p,v,u,g,s=None,y=None):
 # Leave s or y as the single polynomial variable; physical numerator s and fifth y are separate coordinates.
 dd={};nvar=len(z.degrees());ar=(0,0,0,0,0)
 for ex,co in z.to_dict().items():
  i,j,gg,zz,ss=ex[:5];yy=ex[5] if nvar==6 else 0;assert not zz;tag=ss if s is None else yy if y is None else 0;val=int(co.p)*pow(int(co.q),-1,p)*pow(v,i,p)*pow(u,j,p)*pow(g,gg,p)
  if s is not None:val*=pow(s,ss,p)
  if y is not None:val*=pow(y,yy,p)
  dd[tag]=(dd.get(tag,0)+val)%p
 return NP([dd.get(j,0) for j in range(1+max(dd.keys(),default=-1))],p)
def root(g,p):assert g.degree()==1;return (-int(g[0])*pow(int(g[1]),-1,p))%p
def det(a,b,c):return sum((c[i]*(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]) for i in range(3)),0*a[0])
@lru_cache(None)
def ratioforms():
 rd=f.rd;(e,et,pa,pt,qs,J,rs),(A,B,m,ha,hb,H,D,*_)=f.geometry('arithmetic');g,s,y,z=f.gg,f.ss,f.yy,f.rr;a,b,q,at=g*A,g*B,g*s,g*y;x=1-g;c=x-g*f.uu;E3=rd((y-A)*(y-B)*(y-s));H5=rd(J*f.Az(H,4,y)-E3*rs);base=rd(g*g*(B-A)*(s-A)*(s-B));delta=rd(base*H);V=(a,b,q,x);W4,_=f.fifth();rows,*_=f.pencil('arithmetic');rows=[[f.lift(e) for e in w] for w in rows];pp=lambda it:reduce(lambda a,b:rd(a*b),it,f.iY);van=lambda X:pp(j-i for i,j in combinations(X,2));W5=[]
 for i in range(3):
  S=lambda j:rd(j*ley(f.L4,j)) if i==0 else -ley(f.L4,j) if i==1 else ley(f.L3,j);F=lambda j:rd((s-B)*H*invc(ha)*S(a)*(j-b)*(j-q)-(s-A)*H*invc(hb)*S(b)*(j-a)*(j-q)+(B-A)*S(q)*(j-a)*(j-b));vals=[rd(delta*delta*invc(ha)**2*S(a)),rd(delta*delta*invc(hb)**2*S(b)),rd(base*base*S(q)),rd(z*F(x))];R=f.zY
  for j,e0 in enumerate(V):
   other=[a0 for l,a0 in enumerate(V) if j!=l];R-=(-1)**(3-j)*van(other)*pp(at-a0 for a0 in other)*vals[j]*ley(f.L4,e0)
  W5.append(rd(van(V)*delta*J*F(at)*ley(f.L4,at)+H5*rd(R)))
 return rows+[W4,W5],(A,B,H,D,J,H5)
def zrows(p,v,u,g,s,y):
 rs,gu=ratioforms();rows=[[NP([int(fv(f.cz(w,3,j),p,v,u,g,s,y)[0]) for j in range(w.degrees()[3]+1)],p) for w in row] for row in rs];A,B,H,D,J,H5=[int(fv(a,p,v,u,g,s,y)[0]) for a in gu];cx=(1-g)%p;c=(cx-u*g)%p;eta=(s-2+2*v)*(17*s*s-17*(6+8*v)*s+237+380*v);assert len({g*A%p,g*B%p,g*s%p,g*y%p,c,cx})==6 and (H*D*J*H5*eta*g)%p;return rows
@lru_cache(None)
def early():
 h12=QP([16,-1200,41340,-742520,7574820,-46086600,171129375,-391362000,548689800,-454832000,208614000,-47040000,3920000]).numer();rho=ordered()[4];r=f.red(rho*f.sign_t(rho));d=r.to_dict();rr=QP([d.get((0,0,i,0,0),0) for i in range(r.degrees()[2]+1)]);assert (h12,4) in rr.factor()[1];seq=[h12,h12.derivative()]
 while True:
  w=-(QP(seq[-2])%QP(seq[-1]));
  if w.is_zero():break
  y=w.numer();seq.append(y//y.content())
 sign=lambda a:1 if a>0 else -1;var=lambda a:sum(w!=j for w,j in zip(a,a[1:]));counts=[var([sign(z.leading_coefficient())*((-1)**z.degree() if b<0 else 1) if b else sign(z[0]) for z in seq if b or z[0]]) for b in (-1,0,1)];assert counts==[9,9,3];out=[h12];A,B=[f.shrink(a) for a in f.geometry('arithmetic')[1][:2]]
 for j,e in enumerate((A,B)):
  z=f.ev(f.L4,f.red(f.g*e));R=f.red(z*f.sign_t(z));c=R.to_dict();Z=QP([c.get((0,0,i,0,0),0) for i in range(R.degrees()[2]+1)]);q0=Z.factor()[1];assert len(q0)==1 and q0[0][0].degree()==8 and q0[0][1]==1;out.append(q0[0][0].numer())
 assert out[1]!=out[2];print('small ordered residual and early oscillator norm degrees 12,8,8; original residual Sturm',counts,'6,8,8 positive real diagonals',flush=True);return out
