from adaptive_panel import *
import gmpy2 as mp
M=mp.mpfr
def cv(v):return [M(float(x)) for x in v]
def addv(x,y):return [a+b for a,b in zip(x,y)]
def subv(x,y):return [a-b for a,b in zip(x,y)]
def scl(x,a):return [a*b for b in x]
def norm(x):return mp.sqrt(sum(a*a for a in x))
def cf(t,adv,k):return 4*(1+M('.5')*mp.sin(13*t)),adv*(1+M('.4')*mp.cos(7*t)),k*(1+M('.25')*mp.cos(11*t))
def rhsmp(t,y,adv,k):
 d,a,q=cf(t,adv,k);n=len(y)
 return [-(2*d+a)*v-q*v**3+(d+a)*y[i-1]*(i>0)+(d*y[i+1] if i+1<n else 0) for i,v in enumerate(y)]
def solve_tri(l,d,u,r):
 d=d[:];r=r[:];n=len(r)
 for i in range(1,n):
  a=l/d[i-1];d[i]-=a*u;r[i]-=a*r[i-1]
 x=[M(0)]*n;x[-1]=r[-1]/d[-1]
 for i in range(n-2,-1,-1):x[i]=(r[i]-u*x[i+1])/d[i]
 return x
def calc(A0,b0,h0,y0,ts0,st0,adv,k,ded,bits):
 with mp.context(mp.get_context(),precision=bits):
  A=[cv(x) for x in A0];b=cv(b0);h=M(float(h0));y=cv(y0);ts=cv(ts0);st=[cv(x) for x in st0];s=len(A);ss=[];ref=[];ds=[]
  for i in range(s):
   p=y[:];pr=y[:]
   for j in range(i):p=addv(p,scl(ss[j],h*A[i][j]));pr=addv(pr,scl(ref[j],h*A[i][j]))
   g=h*A[i][i];f=rhsmp(ts[i],st[i],adv,k)
   ds+=subv(subv(st[i],p),scl(f,g));ss.append(scl(subv(st[i],p),1/g) if ded else f)
   X=pr[:];d,a,q=cf(ts[i],adv,k)
   for _ in range(30):
    r=subv(subv(X,pr),scl(rhsmp(ts[i],X,adv,k),g))
    dx=solve_tri(-g*(d+a),[1+g*(2*d+a+3*q*v*v) for v in X],-g*d,r);X=subv(X,dx)
    if norm(dx)<=mp.exp2(4-bits)*max(1,norm(X)):break
   else:raise RuntimeError('MPFR Newton')
   ref.append(rhsmp(ts[i],X,adv,k))
  if np.array_equal(b0,A0[-1]):out=st[-1];exact=X
  else:
   out=y[:];exact=y[:]
   for i in range(s):out=addv(out,scl(ss[i],h*b[i]));exact=addv(exact,scl(ref[i],h*b[i]))
  return float(norm(ds)),float(norm(subv(out,exact)))
if __name__=='__main__':
 for meth,ded in product(range(3),range(2)):
  args=(meth,ded,20,5,1,1e-5,1,.1)
  p=subprocess.run([sys.argv[1],*map(str,args)],capture_output=True,text=True,check=True);A,b,c,steps=read(p.stdout)
  for j in sorted({0,len(steps)//2,len(steps)-1}):
   t,h,cnt,y,end,ts,st=steps[j]
   vals={q:calc(A,b,h,y,ts,st,20,5,ded,q) for q in (24,53,113,200)}
   print(json.dumps(dict(args=args,step=j,precision_values=vals)),flush=True)
