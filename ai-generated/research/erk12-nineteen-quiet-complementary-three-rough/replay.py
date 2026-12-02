"""Exact fixed univariate gates for both three-rough chronologies."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from pathlib import Path
import sys
sys.dont_write_bytecode=True
from importlib.util import spec_from_file_location, module_from_spec
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
R = module_from_spec(spec)
spec.loader.exec_module(R)
def pl(A,B):
 o=[Q(0)]*max(len(A),len(B))
 for i,c in enumerate(A):o[i]+=c
 for i,c in enumerate(B):o[i]+=c
 return o
def ml(A,B):
 o=[Q(0)]*(len(A)+len(B)-1)
 for i,x in enumerate(A):
  for j,y in enumerate(B):o[i+j]+=x*y
 return o
def sc(x,A):return [x*y for y in A]
def add(*xs):
 o=[]
 for x in xs:o=pl(o,x)
 return o
def setup(p,a,b,c,d,prime,data):
 xs,_,f,u1,w,jq=data
 zs=(a,b,c,d); tail=(b,c,d); y={z:1-z for z in zs}; gamma=Q(2*y[d],3)
 r={z:w[z]*y[z] for z in zs}; t={z:r[z]*(y[z]-gamma) for z in zs}
 rf={z:w[z]*y[z]**2/2 for z in zs}; qf={z:w[z]*y[z]**2*(y[z]-y[d])/3 for z in zs}
 det=R.unit(r[c]*t[d]-r[d]*t[c],prime)
 def solve(x,z):return sc(1/det,pl(sc(t[d],x),sc(-r[d],z))),sc(1/det,pl(sc(r[c],z),sc(-t[c],x)))
 def K(k,z):return R.ev(jq[z],k)/f[k]-R.ev(jq[z],p)/f[p]
 def contact(k,z):return u1(p,z)*K(k,z)/Q(R.unit(z*(z-p),prime))
 ca=R.interp(zs,[contact(a,z) for z in zs],prime)
 n=[v/R.unit(ca[3],prime) for v in ca]
 Dcd=(b-c)*(b-d)
 Hprime={z:prod(z-j for j in tail if j!=z) for z in tail}
 B={z:[Q(1)] for z in tail}
 for z in tail:
  for w0 in tail:
   if z!=w0:B[z]=R.mul_lin(B[z],w0)
 ud={z:R.unit(R.ev(n,z),prime)/R.unit(R.ev(R.derivative(R.divlin(R.D,p)),z)*u1(p,z),prime) for z in tail}
 G={d:-rf[d],c:w[c]*y[c]**2*(Q(y[c],y[d])-Q(3,2))}
 Wdc=w[c]*y[c]**2*(y[c]-y[d])/R.unit(w[d]*y[d]**2,prime)
 Z={z:[Q(z),Q(-1)] for z in tail}
 Eb=sc(-f[b],add(*(sc(contact(b,z)/R.unit(R.ev(n,z)*Hprime[z],prime),Z[z]) for z in tail)))
 AC,AD=sc(G[c]/ud[c],Z[c]),sc(G[d]/ud[d],Z[d])
 pole=sc(Q(1,c-d),pl(sc(Q(1,b-d),AD),sc(Q(-1,b-c),AC)))
 Zb=sc(1/(ud[b]*Dcd),Z[b])
 Ec,Ed=solve(add(pole,sc(-r[b],Eb),sc(-rf[b],Zb)),add(sc(-t[b],Eb),sc(-qf[b],Zb)))
 Ed=pl(Ed,sc(Wdc/(ud[c]*(b-c)*(c-d)),Z[c]))
 E={b:Eb,c:Ec,d:Ed}
 L={z:ml(sc(-ud[z]*Hprime[z],E[z]),B[z]) for z in tail}
 Bl=add(sc(c-b,L[d]),sc(b-d,L[c]),sc(d-c,L[b]))
 m=pl(L[c],sc(-1,L[b]))
 n1=pl(sc(b,L[c]),sc(-c,L[b]))
 R0=add(*(sc(-ud[z]*E[z][0],B[z]) for z in tail))
 R1=add(*(sc(-ud[z]*E[z][1],B[z]) for z in tail))
 Ql=pl(ml(R0,m),ml(R1,n1))
 return (Bl,Ql),(p,a,b,c,d),E
def compute(prime,xs):
 R.SPLITS[prime]=xs
 xs,card,f,u1=R.fixed(prime)
 w={z:R.unit(R.ev(R.J(card[z]),1),prime) for z in xs}
 jq={z:R.J(R.divlin(R.F,z)) for z in xs}
 data=(xs,card,f,u1,w,jq)
 out=[setup(*o,prime,data) for o in permutations(xs)]
 return out

def run(prime, roots, expected):
 out=compute(prime,roots)
 gates=[]
 for (T,S),_,_ in out:
  R.unit(T[3],prime)
  R.unit(S[5],prime)
  mat=([[0]*i+T+[0]*(4-i) for i in range(5)]
       +[[0]*i+S+[0]*(2-i) for i in range(3)])
  gates.append(R.det(mat,prime))
 assert len(gates)==120 and all(gates) and prod(gates)%prime==expected
 print(f"120 exact cubic/quintic resultant gates {expected} mod {prime}")


if __name__=="__main__":
 run(479,(64,163,240,317,416),5)
 run(1013,(347,468,507,546,667),304)
