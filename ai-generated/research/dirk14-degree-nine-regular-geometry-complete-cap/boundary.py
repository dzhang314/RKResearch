from flint import fmpq_mpoly_ctx,fmpq
c=fmpq_mpoly_ctx.get(['b','a','s']);b,a,s=c.gens();Z=s*0;O=Z+1
QJ=[O*fmpq(k,429)for k in [1,-27,225,-825,1485,-1287,429]]
H=[O*k for k in [0,1,-20,120,-300,330,-132]]
def rawat(f,x):
 z=Z
 for h in reversed(f):z=z*x+h
 return z
def synth(f,x):
 z=f[-1];v=[z]
 for k in f[-2:0:-1]:z=z*x+k;v.append(z)
 return v[::-1]
qs=rawat(QJ,s);S=synth(QJ,s);qa=rawat(S,a);C=synth(S,a);qb=rawat(C,b);N=synth(C,b)
def red(h):
 return divmod(divmod(divmod(h,qb)[1],qa)[1],qs)[1]
def mul(a,b):return red(a*b)
def at(f,x):
 z=Z
 for h in reversed(f):z=mul(z,x)+h
 return red(z)
def rem3(f):
 f=f[:]
 for i in range(len(f)-1,2,-1):
  z=f[i]
  for k in range(3):f[i-3+k]-=mul(N[k],z)
 return [red(t)for t in f[:3]]
B=[Z]*(len(N)+2)
for i,val in enumerate(N):B[i+2]+=val;B[i+1]-=mul(s,val)
hs=at(H,s);rr=[]
for k in range(3):
 I=[Z]*(k+1)+[v*fmpq(1,k+j+1)for j,v in enumerate(B)]
 d=at(I,s);f=[mul(hs,v)for v in I]
 for i,v in enumerate(H):f[i]-=mul(d,v)
 rr.append(rem3(f))
r0,r1,r2=rr
det=red(sum((mul(r0[i],mul(r1[(i+1)%3],r2[(i+2)%3])-mul(r2[(i+1)%3],r1[(i+2)%3]))for i in range(3)),Z))
assert det==Z, str(det)[:300]
print('Tower remainder exactly zero for every ordered triple of distinct remaining Jacobi roots.',flush=True)
