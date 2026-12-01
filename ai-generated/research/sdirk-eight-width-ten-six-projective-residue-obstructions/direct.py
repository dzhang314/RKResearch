"""Independent exact integer input rebuild, weighted projective norms at off-grid sites, complete forward tape checks."""
from six import *
import importlib.util
ll=importlib.util.spec_from_file_location('boundDirectResidue',OLD/'direct.py');bd=importlib.util.module_from_spec(ll);ll.loader.exec_module(bd)
from flint import nmod_mpoly_ctx as MM
def off(W,g):
 # Construct the primitive, univariate sigma resultant directly (no C proposer), then
 # gcd in (Fp[sigma]/f)[pi] to solve for pi. Reject nonseparating samples.
 d=[]
 for t in W:
  dg,ds,dp=t.degrees();a=np.zeros((dp+1,ds+1),np.int64);pw=[pow(g,i,P)for i in range(dg+1)]
  for (i,j,k),v in t.to_dict().items():a[k,j]=(int(a[k,j])+pw[i]*int(v))%P
  d.append(a)
 A=MM.get(('s','t'),P);s,b=[A.from_dict({(int(j),int(k)):int(h[k,j])for k,j in np.argwhere(h!=0)})for h in d[:2]]
 t=s.resultant(b,1).to_dict()
 if not t:return
 f=F([int(t.get((j,0),0))for j in range(271)],P)
 if f.degree()!=270 or not f.gcd(f.derivative()).is_one():return
 f*=pow(int(f.leading_coefficient()),-1,P);a,b=[polyvec(w,P)for w in d[:2]]
 while b:
  h,iv,_=b[-1].xgcd(f)
  if not h.is_one():return
  b=[(m*iv)%f for m in b];v=a[:]
  while len(v)>=len(b):
   j=len(v)-len(b);r=v[-1]
   for i in range(len(b)-1):v[j+i]=(v[j+i]-r*b[i])%f
   v.pop()
  while v and v[-1].is_zero():v.pop()
  a,b=b,v
 if len(a)!=2:return
 y=-a[0];assert all(ev(polyvec(z,P),y,f).is_zero()for z in d[:2]);q,t=top(d[0],18,P),top(d[1],15,P)
 if q.is_zero()or t.is_zero()or(q.degree()<18 and t.degree()<15):return
 c=int(q.resultant(t))*(pow(int(q.leading_coefficient()),15-t.degree(),P)if q.degree()==18 else (-1)**(15*(18-q.degree()))*pow(int(t.leading_coefficient()),18-q.degree(),P))%P
 if c:return [int(f.resultant(ev(polyvec(z,P),y,f)))*pow(c,n,P)%P for z,n in zip(d[2:],(39,40,43,44))]
def main():
 a,_,_=alltests(True);W=make(True)[:2]+a;U,hs=get();_,om=base(P)
 for i,z in enumerate(hs):
  x=bd.fft(list(map(int,z))+[0]*(N-1-z.degree()),om,P);dt=U[i//2];assert sum(k is not None for k in dt)>z.degree();assert all(k is None or k[i%2]==v for k,v in zip(dt,x))
 hits=[]
 for j in range(2,200):
  if pow(j,N,P)==1:continue
  zs=off(W,j)
  if zs is None:continue
  assert zs==[int(h(j))for h in hs];hits.append((j,zs))
  if len(hits)==3:break
 assert len(hits)==3;print('independent original rows, Sylvester, reconstructed even fits and verified off-grid norms',hits,flush=True);final(hs)
if __name__=='__main__':main()
