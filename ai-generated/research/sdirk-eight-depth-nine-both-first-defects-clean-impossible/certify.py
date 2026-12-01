from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z
import sys,os,json,hashlib
R0=Path(__file__).resolve().parent;sys.path.insert(0,str(R0.parent/'sdirk-eight-depth-nine-equal-lost-eight-candidates'));import algebraic as s
from flint import nmod_poly as FF
def run(eq):
 C=ZZ.get(('g','u'));g,u=C.gens();v=u if eq else 2-u;o=s.m.o;R=lambda z:z%(u*u-2*u-1);integer=lambda f:Z([f.to_dict().get((i,0),0)for i in range(1+f.degrees()[0])])
 def norm(f):
  f=R(f);A=C.from_dict({(i,0):a for (i,j),a in f.to_dict().items()if j==0});B=C.from_dict({(i,0):a for(i,j),a in f.to_dict().items()if j==1});q=integer(A*A+2*A*B-B*B)
  if q.is_zero():return q
  return q//q.content()if q.leading_coefficient()>0 else -q//q.content()
 co,M=s.m.core(g,u,v);q=[R(z)//g**4 for z in co];S0=R(q[0]*q[3]-q[1]*q[2])//g**4;P=norm(S0);assert P.degree()==84;fac=sorted(P.factor()[1],key=lambda t:t[0].degree());assert [(f.degree(),e)for f,e in fac]==([(14,2),(56,1)]if eq else[(42,2)])
 h=o.head(g,u);r=o.head(g,v);E=o.N(h,g);O=o.N(r,g);w=lambda z:[R(c+(g-1)*(z[i]if i<len(z)else 0))for i,c in enumerate(o.C(z))]
 def M0(e,n):return R(o.integral(w(e),n))
 def cal(x,y=1):
  return [R(y*a-x*(h[i]if i<len(h)else 0))for i,a in enumerate(o.C(h))]
 def row(x,y=1):return [R(y*a-x*(r[i]if i<len(r)else 0))for i,a in enumerate(o.C(r))]
 def mt(x,y,Xden=1,Yden=1):
  en=cal(x,Xden);rr=row(y,Yden);return R(M0(E,O)*M0(en,rr)-M0(E,rr)*M0(en,O))
 gd={'q0':q[0],'c0':2*g-1,'c1':g*(2+u)-1,'c2':g*(2+2*u)-1,'a':q[1]-(1-g)*q[0],'d':q[2]-g*q[0],'mid':mt(q[1],q[2],q[0],q[0])}
 live=fac[-1][0];gn={n:norm(x)for n,x in gd.items()};res=[cert(live,gn,'same regular'if eq else'conjugate')]
 if not eq:return res
 D=s.build(0,1);D7=R(D[2]);U=norm(D7);J,S,T=[R(D[-1][k])for k in ['piv','S','T']];B0=mt(0,0);Ba=R(mt(g,0)-B0);Bd=R(mt(0,g)-B0);Bad=R(mt(g,g)-B0-Ba-Bd)
 b0=R(B0*J+Bd*S+Bad*T);b1=R(Ba-Bd);req=R(b0*b0+b1*b0*S+T*J*b1*b1)
 assert U==fac[0][0]
 # Along the degree-14 stratum retain early hits too before testing either fourth and the unordered central determinant.
 checks={'J':J,**{n:gd[n]for n in ['c0','c1','c2']},'fourthFront':R(J*(1-g)**2-S*g*(1-g)+T*g*g),'fourthRear':R(J-S+T),'middleBoth':req}
 res.append(cert(U,{n:norm(x)for n,x in checks.items()},'same lost'));return res
def cert(P,guards,tag):
 assert all(P.gcd(h).degree()==0 for h in guards.values());places=[]
 for p in [1009,1033,1049,1097,1129,1153,1201,1249]:
  fp=lambda h:FF(list(map(int,h)),p);mu=fp(P);prod=FF([1],p);parts={n:list(map(int,fp(z)%mu))for n,z in guards.items()}
  for x in parts.values():prod=prod*FF(x,p)%mu
  one,a,b=prod.xgcd(mu)
  if mu.degree()!=P.degree()or not one.is_one():continue
  places.append(dict(p=p,mu=list(map(int,mu)),parts=parts,prod=list(map(int,prod)),a=list(map(int,a)),b=list(map(int,b))))
  if len(places)==2:break
 assert len(places)==2;print(tag,'original irreducible gamma norm degree',P.degree(),'all',len(guards),'literal additional-sink-clock/cofactor/ordered-pair guards have integer gcd 1; two controls',[w['p']for w in places])
 return dict(tag=tag,P=list(map(int,P)),sha={k:hashlib.sha256((';'.join(map(str,w))+';').encode()).hexdigest()for k,w in guards.items()},places=places)
if __name__=='__main__':
 d=run(True)+run(False);s=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';w=R0/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':w.write_text(s)
 else:assert w.read_text()==s
