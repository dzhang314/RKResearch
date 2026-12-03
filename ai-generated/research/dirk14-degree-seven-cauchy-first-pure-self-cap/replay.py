from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
import sympy as S

# Verification of the original marked condition in symmetric coordinates.
x,y,e1,e2,e3=S.symbols("x y e1 e2 e3")
Pi=y**3-e1*y*y+e2*y-e3
T=10*y*y+(5*x-10*e1)*y+3*x*x-5*e1*x+10*e2
M=S.Matrix([[3*x*x-5*e1*x+10*e2,10*e3,5*e3*x],
            [5*x-10*e1,3*x*x-5*e1*x,10*e3-5*e2*x],
            [10,5*x,3*x*x]])
for j in range(3):
    r=S.Poly(S.rem(T*y**j,Pi,y),y)
    assert list(M[:,j])==[r.nth(i)for i in range(3)]
d0,d1,d2=M.adjugate()*S.Matrix([-x,1,0])
R=S.rem(y*(d0/2+d1*y/3+d2*y*y/4)*T,Pi,y)
E=12*x**3-15*e1*x*x+20*e2*x-30*e3
assert S.expand(R.subs(y,x)+x*x*E**2/12)==0
assert S.expand(60*S.integrate(y*Pi,(y,0,x))-x*x*E)==0
a,b,c=S.symbols("a b c")
assert S.expand(60*S.integrate(y*(y-x)*(y-b)*(y-c),(y,0,x))
                +x**3*(3*x*x-5*(b+c)*x+10*b*c))==0
print("Exact chronological marked numerator is a square; the fourth pure self must be zero.")

p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-two-gate-inverse-jacobi"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="3b425430e81461e78cf910a916cf64938cce646c177add0386bba018b87668b0"
with redirect_stdout(StringIO()):
    g=run_path(str(p))
Z,O,bb,nz,dot,integ,card,hull,matrix,solve=[g[k]for k in
    ("Z","O","bb","nz","dot","integ","card","hull","matrix","solve")]
_,z,p,q,s,o=g["Xn"]
Y=[z,p,q]
P4=hull([Z]+Y)
assert integ(P4,p)>0 and integ(P4,q)<0
assert all(w>bb(".015")for w in g["W"])
print("Both original pooled return hulls are strictly nonzero; fixed whole pair masses are positive.")
signs=[]
for X0 in (s,o):
    for mask in range(8):
        earlier=[Y[j]for j in range(3)if mask & (1<<j)]
        if len(earlier)<=2:nz(integ(hull([Z,X0]+earlier),X0))
    assert integ(P4,X0)>0
    V=[integ(poly,X0)for poly in card([Z]+Y+[X0])]
    for a0 in V[1:]:nz(a0)
    signs0=[]
    for order in permutations(range(3)):
        u,v,w=map(Y.__getitem__,order)
        taps=[V[i+1]for i in order]
        ys=[u,v,w]
        cof=[O/nz(prod((y0-y1 for j,y1 in enumerate(ys)if i!=j),start=O))
             for i,y0 in enumerate(ys)]
        h1=u**3/6
        h2,h3=[h1*taps[0]*cof[i]/nz(taps[i]*cof[0])for i in (1,2)]
        A2=solve(matrix([Z,u,v]),[v,v*v/2,v**3/3+h2])
        d31=3*u/2
        d32=(dot(A2,[Z,u**3,v**3])-v**4/4)/nz(h2)
        g1=u/2
        g2=dot(A2,[Z,h1,h2])/h2
        rho=(w-u)/nz(v-u)
        A3=solve(matrix([Z,u,v,w]),[w,w*w/2,w**3/3+h3,
                                   w**4/4+h3*(d31+rho*(d32-d31))])
        res=dot(A3,[Z,h1,h2,h3])-h3*(g1+rho*(g2-g1))
        assert abs(res).lower()>bb(".000009")
        signs0.append("+"if res>0 else "-")
    signs.append("".join(signs0))
assert signs==["+-++-+","--++--"]
print("Both possible first pure receivers require all three preceding distinct clocks; six live taps.")
print("Both fourth literal self taps are nonzero; all 12 direct third marked residuals fail.")
print("Signs in actual lexicographic first-three orders:",*signs)
