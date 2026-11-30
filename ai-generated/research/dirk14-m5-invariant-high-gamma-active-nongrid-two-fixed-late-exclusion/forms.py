"""Original-coefficient-field polynomial inputs for the four paid a placements."""
from sparse_int import P as Poly, var

D=[1,-27,225,-825,1485,-1287,429]
PRIMES=(1237,1361,202751,202987)
def forms():
 s,t,a,_=map(var,range(4))
 cn=Poly
 d=(s-7)*(s-6)*(s-5); q=[cn(24),36*(s-5),12*(s-6)*(s-5),d]
 F=[cn(6),6*(s-4),(s-4)*(s-5)]
 E=-s*(s-7)*(s-2)*(s-1); Z=cn(0)
 def hor(f,x):
  r=Z
  for z in reversed(f):r=r*x+z
  return r
 def div(f,a):
  n=[f[-1]]
  for x in reversed(f[1:-1]):n.append(x+a*n[-1])
  return n[::-1]
 def pseudo(f,q):
  r=f[:]; k=max(0,len(f)-len(q)+1); d=q[-1]
  for j in range(k-1,-1,-1):
   z=r[j+len(q)-1]
   r=[v*d for v in r]
   for i,b in enumerate(q):r[j+i]-=z*b
  assert all((not v) for v in r[len(q)-1:])
  return r[:len(q)-1],k
 def strip(f,var):
  while True:
   q,r=f.linear_div(0,var)
   if r:return f
   assert q
   f=q
 def red(f):
  for j in range(8):f=strip(f,j)
  p=min(k[1] for k in f.d)
  return f.monomial_div(1,p)
 G=div([cn(c) for c in D],a)
 # a absent, variant of active affine normalized.
 gg=[v*t**j for j,v in enumerate(G)]
 r,n=pseudo(gg,q)
 B,_=pseudo([Z]+F,q)
 H=[b-d*a0 for b,a0 in zip(B,F)]
 V=12*sum(gg)
 M=[E*r0-d**n*V*f for r0,f in zip(r,F)]
 J=M[0]-d**(n-1)*V*H[0]
 K=[H[0]*M[j]-H[j]*M[0] for j in (1,2)]
 L=8*d*J**3+4*q[2]*J**2*M[0]+2*q[1]*J*M[0]**2+q[0]*M[0]**3
 absent=[red(f) for f in (*K,L)]
 # a endpoint with no endpoint amplitude payment; t=a.
 ra,na=pseudo([g*a**j for j,g in enumerate(G)],q)
 X=ra[0]*F[1]-ra[1]*F[0] # u d^na det(B_actual,F)
 Y=ra[0]*B[1]-ra[1]*B[0] # eta*u d^(na+1) det(B_actual,F)
 Den=d*X
 Span=sum((ra[0]*(B[1]*F[2]-B[2]*F[1]),
           -ra[1]*(B[0]*F[2]-B[2]*F[0]),
           ra[2]*(B[0]*F[1]-B[1]*F[0])))
 assert B[0]*F[1]-B[1]*F[0]==36*(s-2)*(s-7)*(s-5)
 H=8*d*Y**3+4*q[2]*Y**2*Den+2*q[1]*Y*Den**2+q[0]*Den**3
 endpoint=[red(f) for f in (Span,H)]
 # a internal, unscaled. Q_t and Q_t/(X-a) with shared leading d.
 qt=[q0*t**(3-i) for i,q0 in enumerate(q)]
 qa=hor(qt,a)
 U=div(qt,a)
 assert U[-1]==d
 Ft=[f*t**(2-j) for j,f in enumerate(F)]
 R,n=pseudo(G,U)
 A,k=pseudo(Ft,U)
 BB,m=pseudo([Z]+Ft,U)
 assert (n,k,m)==(4,1,2)
 # If a=2 xi, F times (2X-a), endpoint regular (possibly no divide).
 S=[d**(m-k)*(-a)*A[j]+2*BB[j] for j in range(2)]
 Zt=t*t*E
 V=12*hor(G,t)
 first=[qa]+[red(Zt*(2*t-a)*d**m*R[j]-V*d**n*S[j]) for j in range(2)]
 # If a != 2xi, Q_t/(X-a) actually contains first scalar root.
 H=[BB[j]-t*d**(m-k)*A[j] for j in range(2)]
 M=[Zt*R[j]-d**(n-k)*V*A[j] for j in range(2)]
 J=[t*M[j]-d**(n-m)*V*H[j] for j in range(2)]
 K=H[0]*M[1]-H[1]*M[0]
 L=[4*d*J[j]**2+2*U[1]*J[j]*M[j]+U[0]*M[j]**2 for j in range(2)]
 unfirst=[qa]+[red(f) for f in (K,*L)]
 return {'absent':absent,'endpoint':endpoint,'first':first,'unfirst':unfirst}
