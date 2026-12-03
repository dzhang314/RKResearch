"""No seventh row in the fixed six-row, sole-1-support G flag."""
import contextlib
import io
from pathlib import Path
import runpy

# The replay's third symbol is free; reuse it as the new clock z.
with contextlib.redirect_stdout(io.StringIO()):
    T=runpy.run_path(str(Path(__file__).resolve().parent.parent /
                         "dirk14-three-copy-single-g-two-pair-six" / "replay.py"))
S=T["S"]
R,x,Y,z,y=(T[k] for k in ("R","x","Y","h","y"))
red,eq,dot,J,fit=(T[k] for k in ("red","eq","dot","J","fit"))
sites,X,g,s,E,K,mark=(T[k] for k in ("sites","X","g","s","E","K","mark"))
g=list(g)
s=list(s)


def coeff(p,j):
    return S.Poly(p,Y).nth(j)


def L(p,a):
    return red(sum(coeff(p,j)*E[j].subs(Y,a) for j in range(6)))


def scalar(p,a):
    return red(sum(coeff(p,j)*K[j] for j in range(6)))


F4=S.prod(Y-t for t in sites)
eq(L(F4,z),18*(z-y)/5)
eq(J(F4,1),(2-5*x)/10)
assert red(J(F4,1))!=0 and red(L(F4,0)*L(F4,x))!=0
# At x and zero the same weighted scalar/marked covector is
# nontrivial, also for an erased-weight new copy.  At 1 it is
# nontrivial on (w,G,S).  At y the two (w,S) axes already fill.
for i in range(6):
    ti=X[i]
    eq(J(F4,ti)+g[i]*scalar(F4,ti)+s[i]*L(F4,ti),0)
assert red(s[5]-s[4])!=0
print("Every already-used clock is excluded for a seventh row by the literal blind quartic or by an already-full same-clock feature space.")
print("An erased-weight fresh receiver has S=0 by the same undivided quartic and violates preanchor feature independence.")

F5=F4*(Y-z)
j5=J(F5,z)
l5=L(F5,z)
eq(l5,R(12,5)*(z-y)*(z-y/2))
eq(j5,z**3*(3*x*z*z-15*x*z+20*x-z**3+3*z*z-5)/30)
assert all(red(y/2-a)!=0 for a in sites)
assert red(j5.subs(z,y/2))!=0
eq(j5.subs(z,y),0)
print("The only separated physical scalar pole is z=(x+1)/2, where its actual quintic primitive is nonzero in both embeddings.")

sz=red(-j5/l5)
totals=fit(sites+[z],[z**(j+1)/(j+1)+sz*E[j].subs(Y,z) for j in range(5)])
assert red(g[3]-g[1])!=0
b=red((sz-totals[1]*g[1])/(g[3]-g[1]))
a0,m0=mark[0]
a1,m1=mark[1]
a=red((sz*m0.subs(Y,z)-dot([totals[0],totals[1]-b,totals[2],b,totals[3],totals[4]],
                            s[:5]+[sz]))/(s[5]-s[4]))
row=[totals[0],totals[1]-b,totals[2],b,totals[3]-a,a,totals[4]]
for j in range(6):
    eq(dot(row,[t**j for t in X+[z]]),z**(j+1)/(j+1)+sz*E[j].subs(Y,z))
eq(dot(row,g+[0]),sz)
eq(dot(row,[u*v for u,v in zip(g+[0],X+[z])]),sz)
eq(dot(row,s+[sz]),sz*m0.subs(Y,z))
actual=red(dot(row,[u*v for u,v in zip(s+[sz],X+[z])])-sz*m1.subs(Y,z))
num=R(5,288)*z**3*(z-1)*(z-x)*(z-y)**3
eq(actual*(z-y/2)**2,num)
print("After the unique numeric and marked tap solve, the original A(XS) residual is 5 z^3 (z-1)(z-x)(z-y)^3 / (288 (z-y/2)^2).")
