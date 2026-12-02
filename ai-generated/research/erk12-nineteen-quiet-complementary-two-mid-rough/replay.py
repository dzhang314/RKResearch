"""Exact two-rough change-of-column gates in a fixed cubic algebra."""
import sys
from itertools import permutations
from math import prod
import importlib.util
from pathlib import Path

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-one-late-rough" / "replay.py")
spec=importlib.util.spec_from_file_location('one',source)
M=importlib.util.module_from_spec(spec); spec.loader.exec_module(M); R=M.R
def gates(prime,xs):
 R.SPLITS[prime]=xs
 xs,card,f,u1=R.fixed(prime)
 w={z:R.unit(R.ev(R.J(card[z]),1),prime) for z in xs}
 jq={z:R.J(R.divlin(R.F,z)) for z in xs}
 def K(p,r,z): return R.ev(jq[z],r)/f[r]-R.ev(jq[z],p)/f[p]
 def C(p,r,z): return u1(p,z)*K(p,r,z)/R.Q(R.unit(z*(z-p),prime))
 def one(p,a,b,c,d):
  zs=(a,b,c,d); tail=(b,c,d); y={z:1-z for z in zs}; gamma=R.Q(2*y[d],3)
  r={z:w[z]*y[z] for z in zs}; t={z:r[z]*(y[z]-gamma) for z in zs}
  rr={z:w[z]*y[z]**2/2 for z in zs}; qq={z:w[z]*y[z]**2*(y[z]-y[d])/3 for z in zs}
  delta=R.unit(r[c]*t[d]-r[d]*t[c],prime)
  def solve(x,z): return (x*t[d]-z*r[d])/delta,(z*r[c]-x*t[c])/delta
  ca=R.interp(zs,[C(p,a,z) for z in zs],prime)
  leader=R.unit(R.Q(b-p,R.unit(a-p,prime))*ca[3],prime)
  cb=R.interp(tail,[C(p,b,z)-leader*z**3 for z in tail],prime)+[leader]
  A=M.Alg(prime,ca); u=A.elem([0,1,0]); zero=A.coerce(0); one=A.coerce(1)
  H=lambda x:(x-b)*(x-c)*(x-d)
  Dcd=lambda x:(x-c)*(x-d)
  n=[(ca[1]+u*(ca[2]+u*ca[3]))/ca[3],(ca[2]+u*ca[3])/ca[3],one]
  n_ev=lambda z:n[0]+z*n[1]+z*z
  ud={z:n_ev(z)/R.unit(R.ev(R.derivative(R.divlin(R.D,p)),z)*u1(p,z),prime) for z in zs}
  Hder={z:prod(z-j for j in tail if j!=z) for z in tail}
  K1={z:C(p,b,z)/Hder[z]/n_ev(z) for z in tail}
  kb=lambda x:sum((z-x)*K1[z] for z in tail)-leader
  G={d:-rr[d], c:w[c]*y[c]**2*(R.Q(y[c],y[d])-R.Q(3,2))}
  Wdc=w[c]*y[c]**2*(y[c]-y[d])/R.unit(w[d]*y[d]**2,prime)
  ell=lambda rho,tau,x: G[c]*(c-rho)*(c-tau)*(x-d)/((c-d)*ud[c])+G[d]*(d-rho)*(d-tau)*(x-c)/((d-c)*ud[d])
  eps=lambda rho: (G[d]*(d-rho)/ud[d]-G[c]*(c-rho)/ud[c])/(c-d)
  epsprime=eps(one)-eps(zero)
  Fdb=f[b]*kb(b)
  Fdc,Fdd=solve(-epsprime-r[b]*Fdb,-t[b]*Fdb)
  def gates_I(rho):
   sm={z:ud[z]/(z-rho) for z in tail}
   jcdb=f[b]*(-b)*kb(rho)
   jcdc,jcdd=solve(eps(rho)-r[b]*jcdb,-t[b]*jcdb)
   Wc,Wd=solve(b*rr[b]/sm[b]+ell(rho,zero,b),b*qq[b]/sm[b])
   out=[]
   for j in (0,1):
    Dj=sm[b]*b**j*Fdb+sm[c]*c**j*Fdc+sm[d]*d**j*Fdd
    Uj=sm[b]*b**j*jcdb+sm[c]*c**j*jcdc+sm[d]*d**j*jcdd
    Cj=sm[d]*d**j*Wdc/(sm[c]*(c-d))
    Jb=sm[c]*c**j*Wc+sm[d]*d**j*Wd
    Qb=(Uj+Cj)*Dcd(b)+c*Cj*(b-d)
    lam=(Jb-Qb)/(b*Dcd(b))
    out.append(H(rho)*(Dj-Cj/(rho-c)-lam))
   return out
  pp=[i for i in range(7) if i not in tail]
  pts=pp[:4]
  ys=list(zip(*(gates_I(A.coerce(x)) for x in pts)))
  den=[]
  for vv in ys:
   coeff=[zero]*4
   for x, val in zip(pts,vv):
    pp=[1]; dd=1
    for x2 in pts:
     if x2!=x:
      pp=R.mul_lin(pp,x2); dd*=x-x2
    coeff=[k+v for k,v in zip(coeff,[val*c/dd for c in pp])]
   den.append(coeff)
  return (p,a,b,c,d),den,H,A
 return xs,[one(*order) for order in permutations(xs)]

def det(mat,A):
 d={0:A.coerce(1)}
 ln=len(mat)
 for i in range(ln):
  e={}
  for rep,f in d.items():
   for j in range(ln):
    if rep&(1<<j): continue
    dst=rep|(1<<j)
    val=f*mat[i][j]
    if (rep>>(j+1)).bit_count()%2:val=-val
    e[dst]=e.get(dst,A.coerce(0))+val
  d=e
 return d[(1<<ln)-1]

def run(prime, roots, expected):
 _, rows = gates(prime,roots)
 ans=[]
 for (_,a,b,c,d),G,_,A in rows:
  zero=A.coerce(0)
  def strip(P):
   v=[zero]*3; v[2]=P[3]
   for i in (1,0): v[i]=P[i+1]+b*v[i+1]
   assert (P[0]+b*v[0]).c==(0,0,0)
   return v
  GP=[strip(P) for P in G]
  ans.append(det([[zero]*i+P+[zero]*(1-i) for P in GP for i in range(2)],A).norm())
 assert len(ans)==120 and all(ans) and prod(ans)%prime==expected
 print(f"120 exact padded quadratic determinant norms {expected} mod {prime}")


if __name__=='__main__':
 run(181,(52,81,91,101,130),99)
 run(479,(64,163,240,317,416),180)
 run(1021,(334,395,511,627,688),748)
