from itertools import permutations
from flint import fmpq,fmpq_mpoly_ctx
F=fmpq_mpoly_ctx.get(("a","d","Y"))
a,d,Y=F.gens()
def const(n): return F.constant(n)
def coefficient(p,i):
 return F.from_dict({(I,J,0):v for (I,J,k),v in p.to_dict().items()if k==i})
def J(n):
 num=Y**(n+1)*(Y-1)**(n+1)
 for _ in range(n): num=num.derivative(2)
 r,e=divmod(num,Y*(Y-1));assert not e
 r=r/coefficient(r,n).to_dict()[(0,0,0)]
 assert all(not at(intg(Y**(j+1)*(1-Y)*r),C(1)) for j in range(n))
 return r
def det(A):
 out=const(0)
 for P in permutations(range(len(A))):
    sg=(-1)**sum(P[i]>P[j]for i in range(len(P))for j in range(i+1,len(P)))
    z=const(sg)
    for i,j in enumerate(P): z*=A[i][j]
    out+=z
 return out
def rup(div,k,n):
 W=J(n);m=div.degrees()[2]
 for j in range(n,m-1,-1):
    u=coefficient(W,j)
    W=k*W-u*Y**(j-m)*div
 assert W.degrees()[2]<m
 return [coefficient(W,j)for j in range(m)]



def C(x):return const(x)
def divi(P,Q):
    Z,r=divmod(P,Q); assert not r and Z*Q==P
    return Z
def intg(P):
    return F.from_dict({(I,J,k+1):v/(k+1) for (I,J,k),v in P.to_dict().items()})
def at(P,x):return P.compose(a,d,x)
def gg(ps):
    G=ps[0]
    for p in ps[1:]:G=G.gcd(p)
    return G
B=(1-Y)**3-10*d*d*(1-Y)/7+4*d**3/7
W=(1-Y)**2-4*d*(1-Y)/3+2*d*d/5
L0=divi(at(intg(Y*(1-Y)*W),a),a*a)
L1=divi(at(intg(Y*Y*(1-Y)*W),a),a**3)
M0=divi(at(intg(Y*(1-Y)*B),a),a*a)
M1=divi(at(intg(Y*Y*(1-Y)*B),a),a**3)
E=divi(L0*M1-L1*M0,a)
def certify(k,m,rho,degree_det,degree_row):
 R=k*B-m*W
 Q=(1-Y)*R
 H=-R*(Y-a)*(Y-1+d)
 source=intg(Y*(Y-a)*Q)
 P=C(0)
 for j in range(7,3,-1):
   v=coefficient(source,j)
   P+=v*Y**(j-4)
   source-=v*Y**(j-4)*(Y**2*(Y-a)**2)
 divi(source,E)
 assert coefficient(P,3)==k/7
 Bs=[J(n) for n in range(5,10)]
 V=[rup(H,k,n)for n in range(5,10)]
 D=det([[col[i]for col in V]for i in range(5)])
 G=gg([D,k**20])
 D=divi(D,G)
 G=E.resultant(D,"d")
 assert G.degrees()==(degree_det,0,0)
 for z in [0]:
   row=[(-1)**j*det([[col[i]for e,col in enumerate(V)if e!=j]for i in range(5)if i!=z])for j in range(5)]
   ggk=gg([*row,k**20]); row=[divi(x,ggk)for x in row]
   S=sum((x*B for x,B in zip(row,Bs)),C(0))
   sb=S
   for j in range(sb.degrees()[2],2,-1):
       yj=coefficient(sb,j)
       sb=k/7*sb-yj*Y**(j-3)*P
   v=sb.resultant(P,"Y")
   v=divi(v,gg([v,k**30]))
   rb=E.resultant(divmod(v,E)[1],"d")
   G=G.gcd(rb)
   assert rb.degrees()==(degree_row,0,0)
 assert G==(rho/rho.leading_coefficient())**5
 print("Exact projection degrees",degree_det,degree_row,"gcd",G.degrees()[0],flush=True)

rho0=1080*a**9-17487*a**8+109216*a**7-320412*a**6+305280*a**5+394840*a**4-1174560*a**3+1069200*a**2-432000*a+64800
rho1=540*a**8-7560*a**7+42786*a**6-129636*a**5+228549*a**4-239960*a**3+146880*a**2-48000*a+6400
certify(L0,M0,rho0,200,924)
certify(L1,M1,rho1,195,891)
z0,z1,z2=L0.resultant(M0,"d"),L1.resultant(M1,"d"),L0.resultant(L1,"d")
assert rho0.gcd(rho1)==1
assert z0.gcd(rho1)==z1.gcd(rho0)==gg([z0,z1,z2])==1
print("Both coefficient-zero guards and the overlap are excluded.",flush=True)
