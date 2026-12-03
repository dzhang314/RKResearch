"""Outward-rounded checks from the certified moving old bank, not a raw-mesh fit."""
from pathlib import Path
import os,sys
root=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
sys.path.insert(0,str(root/"erk12-f12-bad-x-regular-moving-high-head"))
from bound import solve
from flint import arb,arb_mat
O=arb(1);Z=arb(0)
def nz(q):assert 0 not in q,q;return q
def plus(a,b):return [(a[i]if i<len(a)else Z)+(b[i]if i<len(b)else Z)for i in range(max(len(a),len(b)))]
def mul(a,b):
 r=[Z]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]+=x*y
 return r
def P(poly,z):
 r=Z
 for c in reversed(poly):r=c+z*r
 return r
def integ(f):return sum((v/(j+1)for j,v in enumerate(f)),Z)
def ip(f,s):return sum((v/((j+s+2)*(j+s+3))for j,v in enumerate(f)),Z)
def solve3(rows,rhs):
 M=arb_mat(rows);nz(M.det());R=M.inv()*arb_mat([[q]for q in rhs]);return [R[i,0]for i in range(3)],M.det()
def main():
 _,d=solve();K=d['K6'];U=K[1:];B=d['Lx'];Y=d['Ly']
 # For this old bank assume the nonzero-pool branch exists. Three literal moment
 # equations determine p0,h0,h1 after a nonzero leading coefficient is forced.
 # With p1=0 these would be the same invertible homogeneous equations.
 rows=[[ip(B,j),-ip(U,j),-ip(U,j+1)]for j in range(3)]
 (p0,h0,h1),det=solve3(rows,[-ip(B,j+1)for j in range(3)])
 r=-p0; hr=nz(h0+h1*r)
 print("Old rank-three lower moment pivot:",det.str(12))
 print("Required denominator pole and coprime lower numerator at the pole:",r.str(12),hr.str(12))
 nz(B[0]*Y[1]-B[1]*Y[0])
 T=[O,-O];tm=[O];m=[None]
 for j in range(1,6):
  tm=mul(tm,T);Re=integ(mul(K,tm));m.append((integ(mul([Z]+B,tm))-h1*Re)/hr)
 m.append((1-r)*m[5]-Re)
 H=[[m[j+i]for i in range(3)]for j in (1,2,3)]
 e0,hank=solve3(H,[m[j+1]/(j+1)for j in (1,2,3)])
 e1,_=solve3(H,[m[j+2]/(j+1)for j in (1,2,3)])
 res=arb_mat([[*e0,Z],[Z,*e0],[*e1,Z],[Z,*e1]]).det()
 nz(res);nz(e0[-1]);nz(e1[-1])
 print("Three-moment Hankel pivot:",hank.str(12))
 print("L0 and L1 constant/linear/quadratic coefficients:")
 print([q.str(12)for q in e0]);print([q.str(12)for q in e1])
 print("Nonzero Sylvester determinant:",res.str(12))
 print("No common first raw reflected clock, irrespective of the remaining actual nodes or either mass split.")
if __name__=='__main__':main()
