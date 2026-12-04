from pathlib import Path
import hashlib,sys
previous=Path(__file__).resolve().parents[1]/'dirk14-six-before-measured-matched-compensator-order-thirteen'
assert hashlib.sha256((previous/'SHA256SUMS').read_bytes()).hexdigest()=='6dc4c0c52d607962b91555a7bb1e1ad212cbb4dd6906602586dd669eb0f3716d'
for line in (previous/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((previous/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(previous))
from ninejoint import *
import ninejoint as jn
from math import prod
seed18='''0.0007113344087206838 0.0632356360771334 0.06438087572847397 0.20515429239794591 0.39970948600753803 0.499219807700166 0.6003537649657216 0.7948505047690314 0.9356199340224024 0.3872369664518367 0.4443175410430623 1.8394862194502957 0.15590330101208977 0.2547070428440479 0.9596531917852682 0.5740584874970533 1.9068361424215357 1.1846229508502149'''.split()
def dual(q):
 get=q.__getitem__;pb,R,u,v=map(get,('pb','r','e','v'));W,N=map(get,('M5','N'));N=N+[u*N[-1]+W[6]];A0,B,C,_=q['coeff'];S=[A0-B*u,B-C*u,C];clean=[[v**j,N[j],W[j],W[j+1]]for j in range(1,6)];rhs=[v**(j+1)/(j+1)for j in range(1,6)]
 ix=max(combinations(range(5),4),key=lambda v:abs(float(M([[t.v for t in clean[i]]for i in v]).det())));av,bv,cv,dv=lin([clean[i]for i in ix],[rhs[i]for i in ix]);T=[bv-cv*u,cv-dv*u,dv];k=value(S,R)/value(T,R);H=add(S,T,-k);s0=H[2];t=-H[1]/s0-R;beta=s0/(1+s0)
 h=hull([D(Z),D(Z),v,v]);hd=[(j+1)*p for j,p in enumerate(h[1:])];pr=[-R,D(O)];pbt=value(pb,t);e=[D(Z),-sum((pb[j]*sum((t**i*N[j-i]for i in range(j)),D(Z))for j in range(1,5)),D(Z))/pbt]
 for j in range(1,8):e.append(t*e[-1]+N[j])
 phi=lambda p,a:dot(p,a[:len(p)]);F=phi(mul(pr,h),e)-beta*phi(mul(pr,hd),N);return locals()
def sy(y,more=False):
 a=y[0];U=y[1:];q=jn.model(a,U,True);d=dual(q);return(q,d)if more else q['out']+[d['F']]
def cert():
 n=18;u=list(map(nn,seed18));ax.WIDTH=n
 def fj(u):
  Y=sy([D(t,[O if i==j else Z for j in range(n)])for i,t in enumerate(u)]);return M([[y.v]for y in Y]),M([y.d for y in Y])
 for k in range(6):
  f,J=fj(u);h=J.solve(f).entries();u=[(v-x).mid()for x,v in zip(h,u)]
 f,J=fj(u);I=M([[v.mid()for v in row]for row in J.tolist()]).inv();rad=A('1e-140');B=[t+A(0,rad)for t in u];_,JB=fj(B);K=M([[int(i==j)for j in range(n)]for i in range(n)])-I*JB;lip=max(sum(abs(q).upper()for q in row)for row in K.tolist());dev=max(abs(q).upper()for q in(I*f).entries());assert dev+lip*rad<rad;return B,(dev,lip,JB.det())
def replay():
 y,c=cert();a,b=y[:2];q,dl=sy(list(map(D,y)),True);g=lambda n:dl[n].v;vv=lambda n:[r.v for r in dl[n]];R,u,v,t,beta=map(g,('R','u','v','t','beta'));m=vv('N');w=vv('W');e=vv('e');h=P(vv('h'));X=P([Z,O]);ra=X-R;S=P(vv('S'));T=P(vv('T'));p=P([x.v for x in q['pb']]);dp=lambda q,l:sum((z*h for z,h in zip(q.coeffs(),l)),Z);zv=lambda z:checks([z]);a0=g('av');L=[];B=[]
 for j in range(2,7):
  xi=X**j;zv(dp(ra*xi,m)-dp(S*xi.derivative(),m));zv(xi(v)-a0*xi.derivative()(v)-dp(T*xi.derivative(),m))
 nz(T(R));nz(g('s0'));nz(1+g('s0'));nz(p(t));zv((S-g('k')*T)(R));zv((S-g('k')*T)(t));nz(t-R);nz(t-u);nz(t-v)
 for j in range(4):
  p0=h*X**j;zv(dp(ra*p0,e)-beta*dp(ra*p0.derivative(),m))
 CC=lambda j:X**(j+3)*(O/(j+3))-v*X**(j+2)*(O/(j+2));pp=CC(0);lam=(dp(ra*pp,e)-beta*dp(ra*pp.derivative(),m))/nz(pp(v))
 for j in range(5):
  sq=CC(j);zv(dp(ra*sq,e)-beta*dp(ra*sq.derivative(),m)-lam*sq(v));B.append([dp(ra*sq.derivative(),e),dp(ra*sq.derivative(),m),sq(v),dp(ra*sq,e)])
 r3=max((abs(M([r[:3]for r in B[:3]]).det()),),key=float);nz(r3);zv(M(B[:4]).det());zv(M(B[:3]+[B[4]]).det());p7=1-q['d'].v*t;print('actual new seven-tail projected solution: a,b',a.str(15),b.str(15),'y7 and physical c7',t.str(13),p7.str(13));print('regular eighteen-variable contraction: radius 1e-140, center, derivative, determinant',*[z.str(7)for z in c]);print('two Pearson coefficients: S(r)/T(r) and leading coefficient',g('k').str(12),g('s0').str(12),'effective slope and measured amplitude',beta.str(13),lam.str(13));print('first three projected rows independent',r3.str(9),'all 5 scalar identities checked with zero new diagonal');return locals()
if __name__=='__main__':replay()

