from anchors import A,P,M,nz,rt,check,O,Z
from twovarcore import qdata,fifth,inter,solve,pp,pri,hull,add,mul,dot
from functools import lru_cache
class J:
 n=4
 def __init__(s,v=0,d=None):
  if isinstance(v,J):s.v,s.d=v.v,v.d
  else:s.v=A(v);s.d=[Z]*J.n if d is None else d
 def __add__(a,b):b=J(b);return J(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
 __radd__=__add__
 def __neg__(s):return J(-s.v,[-v for v in s.d])
 def __sub__(a,b):return a+-J(b)
 def __rsub__(a,b):return J(b)+-a
 def __mul__(a,b):b=J(b);return J(a.v*b.v,[x*b.v+y*a.v for x,y in zip(a.d,b.d)])
 __rmul__=__mul__
 def inv(a):w=1/nz(a.v);return J(w,[-d*w*w for d in a.d])
 def __truediv__(a,b):return a*J(b).inv()
 def __rtruediv__(a,b):return J(b)*a.inv()
 def __pow__(a,k):return J(1)if k==0 else J(a.v**k,[k*a.v**(k-1)*d for d in a.d])
 def sqrt(a):b=a.v.sqrt();return J(b,[v/(2*nz(b))for v in a.d])
@lru_cache(None)
def y0():return rt(lambda z:4875*z**3-9546*z**2+9007*z-5136,'1.14','1.15',900)
def contraction(f,seeds,N,radius='1e-180'):
 J.n=N;n=N;xm=list(map(A,seeds));eye=[[O if i==j else Z for i in range(n)]for j in range(n)]
 def fn(x):
  v=f(*[J(z,eye[i])for i,z in enumerate(x)]);return M([[w.v]for w in v]),M([w.d for w in v])
 for _ in range(6):
  fv,j=fn(xm);d=j.solve(fv).entries();xm=[(x-y).mid()for x,y in zip(xm,d)]
 fv,j=fn(xm);inv=j.inv();r=A(radius);box=[v+A(0,r)for v in xm];_,jb=fn(box);k=M(eye)-inv*jb;rr=max(sum(abs(v).upper()for v in u)for u in k.tolist());off=max(abs(v).upper()for v in(inv*fv).entries());assert rr*r+off<r;return box,jb.det(),rr,off
def sys4(a,t,l,ninth,ret=False):
 ty=type(a);o=ty(1);z=ty(0);y=ty(y0());k0,k1,k2=qdata(y,only=True,t4=a);ds=k1*k1-4*k0*k2;rt0=ds.sqrt();f4=(-k1+rt0)/(2*k2)
 if (f4.v if isinstance(f4,J)else f4)<A('-.0004'):f4=(-k1-rt0)/(2*k2)
 d=qdata(y,f4,t4=a);sl=fifth(d,t);tf=sl['F'];tau=sl['tau'];old=d['ts']+[t];fs=d['fs']+[tf];pc=inter(old,fs);p=[v/l**j for j,v in enumerate(pc)];mu=[sum((v/((i+j+2)*(i+j+3))for j,v in enumerate(p)),z)for i in range(8)];m=solve([mu[i:i+3]for i in range(3)],[-mu[i+3]for i in range(3)])+[o];sa=[dot(m,mu[k:k+4])for k in (3,4)];N=d['N'];u3,v3=[add(mul([-tau,o],q),N,-q[3])[:4]for q in (d['U'],d['V'])]
 def high(t,marked=True):
  ff=pp(pc,t)if marked else z;gg=ff/(t-tau)if marked else z
  return [o,t,t**2,t**3,t**4,z,z,ff,t**5,t*ff],[t,t*t/2,t**3/3,t**4/4+d['k']*ff,t**5/5+pp(d['B'],t)*ff,ff,pp(d['GH'],t)*ff,pp(d['L'],t)*ff,t**6/6+gg*pp(u3,t),gg*pp(v3,t)]
 raw=[(z,z,z),(d['r'],d['fh'][0],d['hh'][0]),(d['s'],d['fh'][1],d['hh'][1])]+[(x,f,z)for x,f in zip(old,fs)];s0=[[o,x,x*x,x**3,x**4,h,x*h,f,x**5,x*f]for x,f,h in raw];s9,tg=high(ninth);M8=[q[:8]for q in s0];E=[];F=[]
 for j in (8,9):
  mix=solve(M8,[row[j]for row in s0]);E.append(s9[j]-dot(s9[:8],mix));F.append(tg[j]-dot(tg[:8],mix))
 pivot=E[0]*F[1]-E[1]*F[0]
 xs=old+[ninth];mark=fs+[s9[7]];M0=[z]+m;cc=[q*l for q in xs];G=[f/(tt-tau)for tt,f in zip(xs,mark)];ev0=[pp(M0,x)for x in cc];mat=[[w,w*x]+[g*x**j for j in range(4)]for x,w,g in zip(cc,ev0,G)];coef=solve(mat,[-x*x*w for x,w in zip(cc,ev0)]);pv=mul(M0,coef[:2]+[o]);wfun=pri(mul([o,-o],p));op=add([pp(wfun,o)],wfun,-1);prod=mul(pv,op);cut=sum((v/(i+1)for i,v in enumerate(prod)),z);out=sa+[pivot,cut];return locals()if ret else out
def get4():
 seed=['.10247614094365833','.4124151701931829','.6483022266670639','1.3427174584179173'];box,det,rr,off=contraction(sys4,seed,4);dat=sys4(*box,True);print('four-variable causal contraction',*[q.str(13)for q in box],det.str(9));return dat
if __name__=='__main__':get4()
