from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
import sys
import sympy as S
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from bank import A,w,c,c0,b,d,O,Z,r,h,roots,g,x,a,cp,profiles,spans,dot,contrasts,den,Q
root=Path(environ.get("RK_RESEARCH_DIR",here.parent))
p=root/"dirk14-degree-nine-all-rank-five-pilots-cap"
assert sha256((p/"SHA256SUMS").read_bytes()).hexdigest()=="5a1e6cc52754d0742a524ede61478a92fb960f6eae1e8e3fc961f8ea12f15a50"
for line in (p/"SHA256SUMS").read_text().splitlines():
 h0,f=line.split(maxsplit=1);assert sha256((p/f).read_bytes()).hexdigest()==h0
# Rational symbolic check of both conflicting Cauchy equalities on the
# zero-integral cubics/quartics/quintics. No degree-nine P4 decoder assumed.
R,L=S.symbols("r L");q0=x*(x-1)*(2*x-1);q=x*(x-1)*(5*x*x-5*x+1);q1=x*(x-1)*(14*x**3-21*x*x+9*x-1)
J=lambda f:S.integrate(f,(x,0,x))
H=lambda f,v:S.integrate(S.div(f-f.subs(x,v),x-v,x)[0],(x,0,1))
def det(u,v,b):
 return S.factor(b(J(u))*b(v)-b(u)*b(J(v)))
F=lambda u:L*u.subs(x,R)-H(u,R)
dets=[det(q,t,F)for t in (q1,q0)];res=S.factor(S.resultant(*dets,L))
constant=S.factor(res/R**6/(R-1)**6);assert constant.is_Rational and constant
for h0 in (0,1):
 F0=lambda f:L*S.diff(f,x).subs(x,h0)-H(f,h0)
 d0,d1=[det(q,t,F0)for t in (q1,q0)]
 assert S.solve(d0,L)==[Q(1,30)] and d1.subs(L,Q(1,30))!=0
B=x**2*(x-1)**2
assert S.factor((J(q)*q1-J(q1)*q)/B**2-(7*(2*x-1)**2+1)/12)==0
print("Three required scalar integration identities conflict: proper Cauchy resultant is a nonzero multiple of r^6(r-1)^6, confluent anchors and real zero-seed term checked separately.")
rank_source=root/"dirk14-measured-prefix-defect-rank-transfer"
if not rank_source.is_dir(): rank_source=here.parent/rank_source.name
assert sha256((rank_source/"SHA256SUMS").read_bytes()).hexdigest()=="ad17661ecf2f5e0bca8da216e3dd82fc65f6e963457fe6ecd90a04e4d9665679"
for line in (rank_source/"SHA256SUMS").read_text().splitlines():
 h0,f=line.split(maxsplit=1);assert sha256((rank_source/f).read_bytes()).hexdigest()==h0
out=StringIO()
with redirect_stdout(out):run_path(str(rank_source/"replay.py"))
assert out.getvalue()==(rank_source/"expected.txt").read_text()
print("Independently pinned generic measured-prefix Hermite rank theorem replayed.")
phi,ds=profiles(A,c,8);ar=[(t,f)for k in range(1,9)for t,f in ds[k]]
f6=[f for k in range(1,7)for _,f in ds[k]];f7=f6+[f for _,f in ds[7]]
assert r==Q(-5,58)
assert g==147684009375*a**2-15501262399560*a-41806678394896
assert len(ar)==200 and len(f6)==37 and len(f7)==85
assert all(dot(b,phi(t))==d(Q(1,den(t)))for k in range(1,7)for t,_ in ds[k])
assert all(not f[6]for f in f7)
assert len([1 for _,f in ds[8]if f[6]])==48
assert [len(spans([v[:k]for v in sub]))for k in (7,8,9)for sub in (f6,f7)]==[4,5,4,6,4,6]
assert len(spans([cp(i)for i in range(5)]+[f6[i]for i in spans(f6)]))==9
assert all(not dot(line,f)for f in f6 for line in contrasts)
assert all(j*j==d(6199) for j in [(roots[1]-roots[0])*d(Q(468838125,656356768))])
print("Explicit six-stage rational seed: all 37 ordinary conditions through order six; appended seventh row pure on 85 through size seven, but has 48 nonzero eighth discrepancies.")
print("Two distinct genuine eighth/ninth rows over Q(sqrt(6199)) at r=-5/58: prefix (rank F6,rank F7) = (4,5),(4,6),(4,6); P4+F6 on nine rows has rank nine. All 200 original profiles enumerated.")
print("Two spare donor rows cannot supply two distinct proper measured sites after this or any covered saturated six-stage core. This is conditional on the old decoder and the one-dimensional eighth-order shape, not a width-20 DIRK barrier.")
