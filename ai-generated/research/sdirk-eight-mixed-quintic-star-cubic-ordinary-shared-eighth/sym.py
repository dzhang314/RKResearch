"""Cubic-star single ordinary hole in the symmetric product of actual fourth and fifth clocks."""
from flint import fmpq_mpoly_ctx,fmpq as Q,nmod_mpoly_ctx,nmod_poly
from functools import lru_cache
K=fmpq_mpoly_ctx.get(('u','t','r','p','X'));u,t,r,p,X=K.gens();zero=K.constant(0);one=zero+1;phi=u**3-4*u*u-u+2
rd=lambda f:f%phi
def co(f,j,k):return K.from_dict({tuple(0 if i==j else k0 for i,k0 in enumerate(v)):c for v,c in f.to_dict().items() if v[j]==k})
def at(f,x,j=4):
 z=zero
 for i in range(f.degrees()[j],-1,-1):z=rd(z*x+co(f,j,i))
 return z
def div(f,d):
 h,s=divmod(f,d);assert not s and rd(h*d)==f;return h
def rem2(f,d1,d2):
 n=f.degrees()[4];a,b=co(f,4,n),co(f,4,n-1);sc=one
 for j in range(n-2,-1,-1):sc=rd(sc*d2);a,b=rd(d2*b-d1*a),rd(sc*co(f,4,j)-d2*p*a)
 # aX+b = d2^(n-1) F mod (d2 X^2+d1 X+d2 p); check the exact division.
 div(rd(sc*f-a*X-b),d2*X*X+d1*X+d2*p)
 return b,a,sc
@lru_cache(None)
def orig():
 U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;C=X**3-Q(3,2)*U*X**2+Q(3,5)*U**2*X-U**3/20;e=X*X-4*X+2;H=(6-18*X+9*X*X-X**3)/8
 q=div(at(L,r)*C-at(C,r)*L,X-r);l0=2*(X-3)*L%e;l1=2*(X-3)*q%e;D=div(L-l0*H,e);W=div(q-l1*H,e);d0,d1,d2=[co(D,4,j) for j in range(3)];w0,w1,w2=[co(W,4,j) for j in range(3)];F=rd(d2*w1-d1*w2);din=d0-d2*p;win=w0-w2*p;S=rd(din*q-win*L);T=rd(din*l1-win*l0);tC=t-u;k=1+2*u-u*u;G=rd(2*at(S,tC)*at(T,t)-k*at(S,t)*at(T,tC));L0=2*(X-3)*(X-r)*T*L%e;N=div((X-r)*T*L-H*L0,e);h0,h1,sc=rem2(H,d1,d2);A0,A1,sa=rem2(N,d1,d2);J0=sc*(d2*h0*A0-d1*h1*A0+d2*p*h1*A1);J1=sc*d2*(h0*A1-h1*A0);den=sa*(d2*h0*h0-d1*h0*h1+d2*p*h1*h1);J=rd(den*L0+e*(J0+J1*X));Z=[rd((z-r)*at(T,z)**2*at(L,z)*den-at(J,z)*at(S,z)) for z in (t,tC)]
 fs=[F,G,*Z];ds=[('U',U),('d2',d2),('normEarly',r*r-4*r+2),('r-t',r-t)]
 for i,N0 in enumerate(fs):
  old=N0;paid=[]
  for name,d in ds:
   j=0
   while True:
    q0,m0=divmod(N0,d)
    if m0:break
    assert rd(q0*d)==N0
    j+=1;N0=q0
   if j:paid.append((name,j))
  fs[i]=N0;print('true symmetric original raw/paid/reduced',i,old.degrees(),paid,N0.degrees(),len(N0.to_dict()),flush=True)
 return fs,d2,D,W

def mr(z,prime,u0):
 P=nmod_mpoly_ctx.get(('t','r','p'),prime);d={}
 for (i,t,r,p,x),q in z.to_dict().items():assert not x;key=(t,r,p);d[key]=(d.get(key,0)+int(q.p)*pow(int(q.q),-1,prime)*pow(u0,i,prime))%prime
 return P.from_dict(d)
def uni(z,prime):d=z.to_dict();return nmod_poly([d.get((i,0,0),0) for i in range(z.degrees()[0]+1)],prime)
