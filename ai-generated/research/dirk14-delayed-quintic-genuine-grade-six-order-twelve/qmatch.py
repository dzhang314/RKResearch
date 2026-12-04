from qprefix import *
from flint import arb as A,arb_mat as M,arb_poly as P,ctx
from fractions import Fraction
ctx.dps=340;Z=A(0);O=A(1)
def nz(x):assert 0 not in x;return x
def check(v,tol='1e-105'):
 for a in v:assert 0 in a and abs(a)<A(tol),a
def embed(x,u,z=None):
 if isinstance(x,(int,Fraction)):return A(x.numerator)/x.denominator
 if z is None:return embed(x.a,u)+u*embed(x.b,u)
 return embed(x.a,u)+z*embed(x.b,u)
def qroots(q):
 c,b,a=q;d=b*b-4*a*c;assert d>0;return [(-b+s*d.sqrt())/(2*a)for s in[-1,1]]
def shape0():
 a=A(28)/25;l=A(3)/4;H=pure();u=(5-A(5).sqrt())/10;zz=qroots([embed(H[t],u)for t in('l0','l1','l2')]);z=next(t for t in zz if t<A('-.02'));ee=qroots([embed(y,u,z)for y in H['K']]);e=next(q for q in ee if A('.428')<q<A('.430'));f=prefix(u,a,z);T=f['T4p'];JT=f['JT'];G=f['G'];E4,F4=f['E'],f['F'];Es=pp(JT,e)/nz(pp(T,e))*pp(G,e)-pp(f['JG'],e);Fs=pp(f['JXT'],e)-e*pp(JT,e)+T[-1]*Es;check([f['lo'],E4*Fs-F4*Es]);nz(Es);nz(E4);return locals()
class D:
 def __init__(s,v,ds=None):
  if isinstance(v,D):s.v,s.d=v.v,v.d
  else:s.v=A(v);s.d=[Z,Z]if ds is None else ds
 def __add__(x,q):q=D(q);return D(x.v+q.v,[v+w for v,w in zip(x.d,q.d)])
 __radd__=__add__
 def __neg__(x):return D(-x.v,[-t for t in x.d])
 def __sub__(x,q):return x+(-D(q))
 def __rsub__(x,q):return D(q)-x
 def __mul__(x,q):q=D(q);return D(x.v*q.v,[v*q.v+w*x.v for v,w in zip(x.d,q.d)])
 __rmul__=__mul__
 def inv(x):v=1/nz(x.v);return D(v,[-t*v*v for t in x.d])
 def __truediv__(x,q):return x*D(q).inv()
 def __rtruediv__(x,q):return D(q)*x.inv()
 def __pow__(x,n):return D(x.v**n,[n*x.v**(n-1)*t for t in x.d])if n else D(1)
def scalar(m,n,pre,ret=False):
 u,a,z,e,l=[pre[k]for k in('u','a','z','e','l')];class0=type(m);co=lambda v:class0(v);z0=co(0);o=co(1);xs=[1-u,u,O,a];f0=pre['f']['f'][2:];ff=list(map(co,f0));rr=[co(q*l)for q in xs];me=[z0,co(e*l),m,n,o];MV=hull(me);mat=[]
 for j in range(4):mat.append([sum((v/(j+i+k+1)for k,v in enumerate(MV)),z0)for i in range(6)]+[z0])
 mat.extend([[t**i for i in range(6)]+[y]for t,y in zip(rr[:3],ff[:3])]);ans=solve(mat,[z0]*4+[t*y for t,y in zip(rr[:3],ff[:3])]);pc=ans[:6];tau=ans[-1];T=mul(MV,pc);HH=[sum((T[k]/(k-j)for k in range(j+1,len(T))),z0)for j in range(len(T)-1)];I=[mod([z0]*j+HH,pc)[1]for j in range(5)];lc=solve([list(s)for s in zip(*I)],[z0,-tau,o,z0,z0]);vv=[pp(lc,t)/(t-tau)for t in rr];corr=inter(rr[:3],[y/f for y,f in zip(vv[:3],ff[:3])]);V4=vv[3]-ff[3]*pp(corr,rr[3]);S0=me[1]/pp(HH,me[1]);out=[pp(pc,rr[3])-(rr[3]-tau)*ff[3],co(pre['E4'])*S0-co(pre['Es'])*V4]
 return locals()if ret else out
def joint():
 pre=shape0();xn=[A('.234241324869633'),A('.8792598974363828')]
 def fx(x):
  fs=scalar(D(x[0],[O,Z]),D(x[1],[Z,O]),pre);return M([[q.v]for q in fs]),M([q.d for q in fs])
 for _ in range(6):
  f,j=fx(xn);h=j.solve(f).entries();xn=[(v-w).mid()for v,w in zip(xn,h)]
 f,j=fx(xn);J=M([[z.mid()for z in row]for row in j.tolist()]).inv();rad=A('1e-185');box=[v+A(0,rad)for v in xn];_,jb=fx(box);K=M([[1,0],[0,1]])-J*jb;rag=max(sum(abs(t).upper()for t in row)for row in K.tolist());dis=max(abs(t).upper()for t in(J*f).entries());assert dis+rad*rag<rad;d=scalar(*box,pre,True);return pre,d,(dis,rag,jb.det())
if __name__=='__main__':
 p,d,ce=joint();print('prefix',*[p[k].str(14)for k in('a','z','e','E4','Es','F4','Fs')]);print('scalar',*[v.str(14)for v in d['me']],d['tau'].str(13),'fourth vector ratio',(d['V4']/d['S0']).str(14),'contraction',*[v.str(11)for v in ce])
