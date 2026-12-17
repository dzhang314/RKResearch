from itertools import combinations
from math import comb, prod
import sympy as sp
Y,r,X=sp.symbols("Y r X")
D=lambda y:132*y**5-330*y**4+300*y**3-120*y*y+20*y-1

def run():
 p=50033
 assert sp.isprime(p)
 g=[i for i in range(p) if D(i)%p==0]
 assert g==[679,25004,25017,25030,49355]
 assert all(i not in (0,1) and (660*i**4-1320*i**3+900*i*i-240*i+20)%p for i in g)
 inv=lambda k:pow(int(k)%p,-1,p)
 Pol=lambda Z,f:sp.Poly(f,Z,modulus=p)
 # Ordinary integration of polynomials with constant field coefficients.
 def integral(f):
  return sum(int(x)*inv(1+j) for (j,),x in Pol(Y,f).terms())%p
 def I(f):
  return sum(int(x)*inv(2+j)*Y**(j+1) for (j,),x in Pol(Y,f).terms())
 def det(A,add,mul,ng,zero,one):
  n=len(A)
  tab={0:one}
  for i in range(n):
   nxt={}
   for k,v in tab.items():
    for j in range(n):
     if (k>>j)&1:continue
     q=mul(v,A[i][j])
     if (k>>(j+1)).bit_count()%2:q=ng(q)
     b=k|(1<<j)
     nxt[b]=add(nxt.get(b,zero),q)
   tab=nxt
  return tab[(1<<n)-1]
 fpdet=lambda A:det(A,lambda x,y:(x+y)%p,lambda x,y:x*y%p,lambda x:-x%p,0,1)
 stats=[[] for _ in range(8)]; same=[]
 for a in g:
  for c,d in combinations([v for v in g if v!=a],2):
   u,t=(v for v in g if v not in (a,c,d))
   ds=(a-u)*(a-t)+u*t
   n=a*u*t
   R=ds*Y-n
   pi=prod(Y-v for v in (c,d,u,t))
   Pxy=Y*Y-(a*(1-r)+r*(c+d))*Y+r*c*d
   J=(Y-a)**2*R
   G=-r*R*(6*Y*Y-15*a*Y+10*a*a)+((ds*a-n)*a**3*inv(prod(a-v for v in (c,d,u,t)))%p)*(r-1)*(Y-a)*(Y-u)*(Y-t)
   j=sp.Poly(sp.rem(J,Pxy,Y),Y)
   k=sp.Poly(sp.rem(G,Pxy,Y),Y)
   gate=Pol(r,j.nth(0)*k.nth(1)-j.nth(1)*k.nth(0)).exquo(Pol(r,r))
   assert gate.degree()==2,("degree",gate.as_expr())
   leader=int(gate.LC())%p
   gate=gate.monic()
   stats[0].append(leader)
   g0,g1=[int(gate.nth(i))%p for i in range(2)]
   zero=(0,0);one=(1,0); z=(0,1)
   def const(x):return (int(x)%p,0)
   def elt(f):
    f=Pol(r,f).rem(gate)
    return tuple(int(f.nth(i))%p for i in range(2))
   def add(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
   def ng(x):return tuple(-i%p for i in x)
   def sub(x,y):return add(x,ng(y))
   def mul(x,y):
    v=x[1]*y[1]
    return ((x[0]*y[0]-v*g0)%p,(x[0]*y[1]+x[1]*y[0]-v*g1)%p)
   def norm(x):
    a0,a1=x
    return (a0*(a0-a1*g1)+a1*a1*g0)%p
   def inve(x):
    v=inv(norm(x))
    return ((x[0]-x[1]*g1)*v%p,-x[1]*v%p)
   def sumr(xs):
    v=zero
    for x in xs:v=add(v,x)
    return v
   def prodr(xs):
    v=one
    for x in xs:v=mul(v,x)
    return v
   def ev(f,x):
    v=zero
    for t in reversed(f):v=add(t,mul(x,v))
    return v
   def lin_change(f):
    out=[zero]*len(f)
    for i,v in enumerate(f):
     for j in range(i+1):out[j]=add(out[j],mul(const(comb(i,j)*(-1)**(i-j)*2**j),v))
    return out
   def resultant(f,g):
    m,n=len(f)-1,len(g)-1
    fr=list(f)[::-1];gr=list(g)[::-1]
    A=[[zero]*i+fr+[zero]*(n-1-i) for i in range(n)]+[[zero]*i+gr+[zero]*(m-1-i) for i in range(m)]
    return det(A,add,mul,ng,zero,one)
   L=Y*(Y-a)**2*inv(4)
   M=I(L)
   P4=(Y-c)*(Y-d)*(Y-a)*(Y-a*inv(2))
   Q=2*Y**2+(a-3*c-3*d)*Y+3*c*d
   m=Y*(6*Y*Y-15*a*Y+10*a*a)
   IQ=Pol(Y,I(P4)).exquo(Pol(Y,Y))+Pol(Y,(a-c-d)*m*inv(120)-(Y-a)**2*Q*inv(12))
   assert IQ.is_zero
   fs=[M,Y*M,I(M),I(P4)]
   A=[[integral(Y**(i+1)*(Y-1)*f) for i in range(5)] for f in fs]
   pp=[((-1)**i*fpdet([[r0[j] for j in range(5) if i!=j] for r0 in A]))%p for i in range(5)]
   assert any(pp),"moment rank"
   stats[1].append(next(v for v in pp if v))
   ss=a*(1-r)+r*(c+d)
   cc=r*c*d
   a0=elt((u*t-cc)*(ds*ss-n)+ds*cc*(ss-u-t))
   a1=elt(-n*(ss-u-t)-ds*(u*t-cc))
   stats[2].append(norm(a1))
   b=ng(mul(a0,inve(a1)))
   piv=prodr(sub(b,const(v)) for v in (c,d,u,t))
   stats[3].append(norm(piv))
   pol=[const(x) for x in pp]
   pi2=[const(Pol(Y,pi).nth(i)) for i in range(5)]
   eta=ng(mul(ev(pol,b),inve(piv)))
   Z=[add(x,mul(eta,y)) for x,y in zip(pol,pi2)]
   C3=[zero]*4
   for i in range(3,-1,-1):
    C3[i]=Z[i+1]
    Z[i]=add(Z[i],mul(b,C3[i]))
   assert Z[0]==zero,"not quot"
   stats[4].append(norm(C3[-1]))
   assert norm(C3[-1])
   stats[5].append(norm(ev(C3,const(2*a-1))))
   W=lin_change(C3)
   E=[elt(cc),elt(-ss),one]
   stats[6].append(norm(resultant(E,W)))
   stats[7].append(norm(resultant(C3,W)))
   assert all(stats[i][-1] for i in range(8))

   # Equal raw clocks: one actual adjacent tap, retained in both rows.
   PX=lambda f:Pol(X, f)
   rx=PX(R.subs(Y,X))
   bx=PX((X-c)*(X-d))
   area=PX(M.subs(Y,X)).exquo(PX(X))
   pi_x=PX(pi.subs(Y,X))
   scale=4*rx.eval(a)*Pol(Y,M).eval(a)*inv(a*pi_x.eval(a))
   gx=-4*rx*area+int(scale)*pi_x
   jx=bx*PX(X-a)*rx
   t0=2*(a-2*u)*(a-2*t)
   hh=(rx*(PX(X-a)*jx-PX(c+d-2*X)*gx)+t0*bx*gx).exquo(PX(X-a))
   mm=rx*PX(2*X-a)*PX(Q.subs(Y,X))+((c+d-a)*rx-t0*bx)*PX(X*(X-a))
   assert (hh.degree(),mm.degree())==(5,4)
   rr=int(hh.resultant(mm))%p
   assert rr
   same.append(rr)
 assert all(len(v)==len(same)==30 for v in stats)
 receipts=[prod(xs)%p for xs in stats]
 assert receipts==[26591,6645,36250,17096,48352,43376,9640,30380]
 assert prod(same)%p==39561
 print(p,30,receipts,prod(same)%p)

run()
