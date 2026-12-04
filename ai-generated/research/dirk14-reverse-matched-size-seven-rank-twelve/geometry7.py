from pathlib import Path
import sys,hashlib,os
up=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))/'dirk14-reverse-matched-fourteen-real-sites'
assert hashlib.sha256((up/'SHA256SUMS').read_bytes()).hexdigest()=='59ded56fec2173bbf5f90a7497f488d90918408ac7d41cb13e3f3dd684bf1c10'
for ent in (up/'SHA256SUMS').read_text().splitlines():
 dig,fn=ent.split();assert hashlib.sha256((up/fn).read_bytes()).hexdigest()==dig
sys.path.insert(0,str(up))
import arithmetic as ar
import reverse_geometry as rg
from reverse_geometry import *
from itertools import permutations
from method import cp,zm,av
ar.width=7
def ddot(v,w):return sum((x*y for x,y in zip(v,w)),D(Z))
def gate(t7,z7,t8,z8,detail=False):
 cs=list(map(c,c0))+[t7,t8];fs=list(map(c,oldf))+[z7,z8];hs=list(map(c,oldh))+[D(Z),D(Z)];a=Ao
 vs=[cp(cs,j)for j in range(5)]+[hs,fs]
 r3=[ddot(row,cp(cs,3))-t**4/4 for row,t in zip(a,cs)];al=r3[2]/f3;bet=(r3[1]-al*fs[1])/hs[1]
 def target(v,mod,known):
  act=[ddot(row,v)for row in known];ids=(2,4)if len(known)==6 else (2,4,6)
  p=fit([cs[i]for i in ids],[(act[i]-pp(mod,cs[i]))/fs[i]for i in ids])
  vv=[pp(mod,t)+z*pp(p,t)for t,z in zip(cs,fs)];vv[1],vv[3]=act[1],act[3];return vv
 e4=target(cp(cs,4),[Z]*5+[O/5],a);ef=target(fs,[],a)
 out=[cs,[t*t/2 for t in cs],[t**3/3+h for t,h in zip(cs,hs)],[t**4/4+al*z+bet*h for t,z,h in zip(cs,fs,hs)],e4,fs,ef]
 m=[v[:7]for v in vs];a7=lin(m,[v[6]for v in out]);seven=a+[a7]
 q1,q2=cp(cs,5),[t*z for t,z in zip(cs,fs)];t1=target(q1,[Z]*6+[O/6],seven);t2=target(q2,[],seven)
 E=[];V=[]
 for q,tq in ((q1,t1),(q2,t2)):
  p=lin(list(zip(*m)),q[:7]);E.append(q[7]-ddot(p,[v[7]for v in vs]));V.append(tq[7]-ddot(p,[v[7]for v in out]))
 if detail:return E,V
 return E[0]*V[1]-E[1]*V[0]
def rows(xx):
 eq=rg.expressions(xx[:4],xx[4]);raw,fs,hh,mu,k,S,F,L,*_=rg.expressions(xx[:4],xx[4],True)
 zz=[pp(F,t)/pp(L,t)for t in xx[5:]]
 for t,z in zip(xx[5:],zz):eq.append(z*z+pp(S,1-t)*z-k*pp(card(Ty),1-t))
 eq.append(gate(xx[5],mu*zz[0],xx[6],mu*zz[1]))
 return eq
def ej(xs):
 vs=rows([D(z,[O if i==j else Z for j in range(7)])for i,z in enumerate(xs)])
 return M([[q.v]for q in vs]),M([dm(q)for q in vs])
cc=[A(v).mid()for v in ('.199074773041655906','-.0872110401427889094','.00975105453380184676','.234789945997605936','.915288303417076108','2.03757367238766991','.987597135940452821')]
for it in range(12):
 res,J=ej(cc);dx=sole(J,[v[0]for v in res.tolist()]);cc=[(x-z).mid()for x,z in zip(cc,dx)]
radius=A('1e-150');bb=[z+A(0,radius)for z in cc];res,J=ej(cc);rs,jb=ej(bb);P0=J.inv()
E7=max(abs(t[0]).upper()for t in (P0*res).tolist());lip7=max(sum((abs(z).upper()for z in rr),Z).upper()for rr in (M([[int(i==j)for j in range(7)]for i in range(7)])-P0*jb).tolist())
assert E7+lip7*radius<radius,(E7,lip7)
def details(bx):
 xx=[D(z)for z in bx]
 return rg.expressions(xx[:4],xx[4],True)
raw7,_,_,mu7,k7,S7,F7,L7,*tail7=details(bb)
mu=mu7.v;k=k7.v*mu**2;S=mu*pcompose(poly(S7),1-X);F=poly(F7);L=poly(L7)*(O/mu)
G=F**2+S*L*F-k*T0*L**2;lasts=[(t.v,z.v*mu)for t,z in raw7];Q3=poly(tail7[-1])
Q,rrr=divmod(G,hull0([t for t,z in lasts]+[c3,s,bb[5],bb[6]]));assert Q.degree()==3
def fp(t):return F3(t)+Q3(t)*prod((t-x for x in unused),start=O)
def direct(t):
 z=fp(t)/nz(L(t));return z*(z+S(t))-k*T0[8]*prod((t-x for x in rootsT),start=O)
extra=[isolate(direct,t,'1e-6')for t in('.20134488','.38998621','.7850321')]
ex=bb[5:7]+extra
def rough(t,z=None):
 z=fp(t)/nz(L(t))if z is None else z
 nodes=[c3,s]+[y for y,v in lasts]+ex;other=[t-y for y in nodes if 0 not in t-y];assert len(other)==13
 return t,k*L(t)/nz(z*G[14]*prod(other,start=O)),z
def measure(t):return t,(H_0(t)+O/nz(fp(t)))/nz(T0[8]*prod([t-y for y in rootsT if 0 not in t-y],start=O)),Z
roughs=[rough(t)for t in ex];start=[measure(Z),(g.c[1],Z,g.f[1]),rough(c3,f3),(g.c[3],Z,g.f[3]),rough(s,f5),measure(s)]
suffix=[measure(t)for t in measured[2:]]+[rough(t,z)for t,z in lasts]
def ordered(pm=(0,1,2,3,4)):
 assert pm[:2]==(0,1)
 c,w,f=map(list,zip(*(start+[roughs[i]for i in pm]+suffix)));h=g.h[:6]+[Z]*14
 raw=[b*(Kphys(x)-Kphys(O)*z/f[-1])for x,b,z in zip(c,w,f)]
 for i in(0,5,11,12):raw[i]-=g.I(Kphys*divmod(M4,X-c[i])[0])/nz(M4.derivative()(c[i]))
 fac=w[18]*(1-c[18])**3/nz(6*raw[18]);r=[x*fac for x in raw]
 return c,w,f,h,r
