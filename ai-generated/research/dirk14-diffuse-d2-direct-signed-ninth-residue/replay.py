#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import permutations
from pathlib import Path
import runpy
from flint import arb_poly,arb_mat,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-ninth-confluent"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="169310fee84b53abbc2c100797eb963c8be3ee4fd43e294107ad8b43af26766c"
for l in M.read_text().splitlines():
    h0,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as check:
    S=runpy.run_path(str(D/"replay.py"))
assert check.getvalue()==(D/"expected.txt").read_text()
for n in ("X","Y","I","B","U","R","F","Hbar","V","MV","Xall","Ys","ysall","w","h","s","g","gt","y","tau",
          "rv","rnum","anum","intdiff","ff","ff0","fh","fdel","fint","solve","dot","nz","A6","d0","cardinal","om"):
    globals()[n]=S[n]
ctx.dps=355
def eq(a,b=0):
    c=a-b
    assert 0 in c and abs(c)<B("1e-3"), c
eq(R[3],I)
R=arb_poly([R[j]for j in range(3)]+[I])
reduce=lambda p:arb_poly(U["divmon"](p,R)[1])
def mul(p,q):return reduce(p*q)
def det(M):
    n=len(M)
    D=arb_poly()
    for p in permutations(range(n)):
        t=arb_poly([(-1)**sum(p[j]>p[k]for j in range(n)for k in range(j+1,n))])
        for j in range(n):t=mul(t,M[j][p[j]])
        D+=t
    return D

e8=Xall[7]
ell=solve(list(map(list,zip(*MV))),[f(e8)for f in V])
Q=ell[0]*(R[1]+R[2]*X+X**2)+ell[1]*(R[2]+X)+ell[2]
C=reduce(F(e8)*X*Hbar*Q)
xl=Xall[4]
for i in (11,12,13):
    x=Xall[i]
    xx=nz(x-xl)
    eq(C(x),cardinal(x)*om.derivative()(x)/xx)
print("Receiver Lagrange derivative and cubic old factor cancel on all three original separated sites.")

A=[[arb_poly([gt*tau**j-rv[j](tau)]),arb_poly([g*y**j-rv[j](y)]),reduce(rnum[j])]for j in range(3)]
D=[reduce(z)for z in anum]
pivot=det(A)
num=[det([[D[i] if j==k else A[i][j]for j in range(3)]for i in range(3)])for k in range(3)]
res=[]
for f,pi,r,df,af in zip(ff,ff0,fh,fdel,fint):
    d8=w[7]*(dot(A6[7],f[:8])-h[7]*pi(y))
    coeffs=[arb_poly([f[j]-r(Ys[j])])for j in (6,7)]+[reduce(df)]
    res.append(sum((mul(c,u)for c,u in zip(coeffs,num)),arb_poly())+mul(pivot,reduce(af)+d8*C))
    assert res[-1].degree()<=2
# A second, numerically stable exact evaluation of these same coefficients:
# the proof gives the value at each of the three actual cubic roots. Use
# those values to enclose the unique quadratic without broad monomial cancellation.
ys= Xall[11:]
ve=[[],[]]
for i,x in enumerate(ys):
    cc=[[gt*tau**j-rv[j](tau),g*y**j-rv[j](y),rnum[j](x)]for j in range(3)]
    mc=nz(arb_mat(cc).det())
    ic=nz(intdiff(x))
    d1,d4,_=d0["errs"][i]
    sep=nz(x-xl)
    ne=[d1/sep,(s*d4-s**(-3)*d1)/sep]
    assert all(t<0 for t in ne),ne
    for j in range(2):
        val=ne[j]*mc*ic
        assert 0 in res[j](x)-val
        ve[j].append(val)
sharp=[arb_poly.interpolate(ys,z)for z in ve]
for p,q in zip(res,sharp):
    for j in range(3):assert 0 in p[j]-q[j]
print("Degree-two quotient residues; sharp value reconstruction from both true divided debts on all three receivers.")

p,q=sharp
nz(p[2]);nz(q[2])
l=q[2]*p-p[2]*q
eq(l[2])
x=-l[0]/nz(l[1])
assert abs(R(x))>B(".000001")
print("Live linear subresultant: the sole potential common-residue receiver does not lie on the cubic.")
print("No new ninth or order claim; the quotient criterion is conditional on the original live signed geometry.")
