"""Independent modular primitive/propagation/weighted moment and two-anchor checks (stdlib only)."""
from math import factorial,comb,prod
def run(p,q):
 inv=lambda a:pow(a%p,-1,p);I,T=7*q%p,(7*q+2)%p;t,c=2*q%p,3*q%p
 def cut(f):
  while f and f[-1]%p==0:f.pop()
  return[x%p for x in f]
 def add(f,g):return cut([(f[i]if i<len(f)else 0)+(g[i]if i<len(g)else 0)for i in range(max(len(f),len(g)))])
 def mul(f,g):
  out=[0]*max(0,len(f)+len(g)-1)
  for i,w in enumerate(f):
   for j,v in enumerate(g):out[i+j]=(out[i+j]+w*v)%p
  return cut(out)
 def ev(f,v):return sum(a*pow(v,i,p)for i,a in enumerate(f))%p
 def pri(f):
  a=[0]+[v*inv(i+1)%p for i,v in enumerate(f)];a[0]=-ev(a,-1)%p;return cut(a)
 def n(f):return add(pri(f),[-v for v in f])
 def mu(k,f):
  for _ in range(k):f=n(f)
  return ev(pri(f),T-1)*inv(T)%p
 def red(a,b):
  a=cut(a[:])
  while len(a)>=len(b):
   r=a[-1]*inv(b[-1])%p;delta=len(a)-len(b);a=cut([v-(r*b[i-delta]if i>=delta else 0)for i,v in enumerate(a)])
  return a
 def gcd(a,b):
  while b:a,b=b,red(a,b)
  return [t*inv(a[-1])%p for t in a]
 def det(M):
  if len(M)==1:return M[0][0]%p
  return sum((-1)**j*v*det([row[:j]+row[j+1:]for row in M[1:]])for j,v in enumerate(M[0]))%p
 def ip(f,deg):
  out=[]
  for j in range(deg+1):
   v=[f(j)]
   for k in range(deg+1):
    if k!=j:v=mul(v,[-k*inv(j-k),inv(j-k)])
   out=add(out,v)
  assert all(ev(out,i)==f(i)for i in range(deg+1,deg+6));return out
 L=n(n(n([1])));anchor=lambda a:mu(3,mul(mul([-a,1],[-c,1]),L));slo=(anchor(0)-anchor(1))%p;a=anchor(0)*inv(slo)%p;assert anchor(a)==0
 base=mul([-1,-2,1],[-t,1]);A=ip(lambda z:(mu(7,[1])*ev(base,c)*(c-z)-ev(L,c)*mu(4,mul(base,[-z,1])))%p,1)
 def H(x):
  W=mul([-x,1],[-a,1]);m=[mu(2,[0]*j+W)for j in range(5)];return det([[m[i+j]for i in range(3)]for j in range(3)])
 G=ip(H,3);assert gcd(A,L)==gcd(G,L)==[1]and ev(A,I)and H(I)and H(c)
 # Literal two-site equations at each cut: reconstruct both weighted row taps from the
 # independent transported column sums and their actual affine first moments.
 donors=[x for x in range(p)if (x*x-2*x-1)%p==0];assert len(donors)==2
 cases=0
 for m in(2,3,4):
  for z,cc in((donors[0],donors[1]),(t,c),(8,19)):
   for r,s in ((t,c),(11,13),(donors[0],donors[1])):
    W1,W2=17,21;R1,R2=22,39;mu1,mu2=[(I+(m-1)*j)*inv(m)%p for j in(z,cc)]
    V=[[R1*(s-mu1)*inv((s-r)*W1)%p,R2*(s-mu2)*inv((s-r)*W1)%p],[R1*(mu1-r)*inv((s-r)*W2)%p,R2*(mu2-r)*inv((s-r)*W2)%p]]
    assert all((W1*V[0][j]+W2*V[1][j])%p==(R1,R2)[j]and (r*W1*V[0][j]+s*W2*V[1][j])%p==((R1,R2)[j]*(mu1,mu2)[j])%p for j in (0,1))
    assert (m*(s-r)*W1*W2*det(V)-(m-1)*(cc-z)*R1*R2)%p==0 and det(V);cases+=1
 print('literal',p,q,'27 two-tap transports, integrated anchor',a,'head/Hankel',A,G,'two cubic gcds and unit values',ev(A,I),H(c),H(I));assert cases==27
if __name__=='__main__':run(191,138);run(233,35)
