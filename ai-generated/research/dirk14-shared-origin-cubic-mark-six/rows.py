"""True pole-at-the-shared-origin five-mark reverse prefix."""
from sympy import Matrix, Poly, Rational as Q, symbols, factor, cancel, prod, QQ, CRootOf, oo
from sympy.polys.matrices import DomainMatrix
x,z=symbols('x z')
def card(xx):
    return [Poly(prod((x-s)/(t-s)for j,s in enumerate(xx)if j!=i),x)for i,t in enumerate(xx)]
def fit(xx,yy):
    return cancel(sum(p.as_expr()*v for p,v in zip(card(xx),yy)))
def out(rows,xs,j,gs=None):
    return [sum(v*(1 if not j else t**j)*(1 if gs is None else g)
                for v,t,g in zip(arr,xs,[0]*len(xs)if gs is None else gs))
            for arr in rows]
def rowMat(xs,n,gs=None,mm=None):
    return Matrix([[1 if not j else t**j for t in xs]for j in range(n)]+
                  ([]if gs is None else [[g*t**k for g,t in zip(gs,xs)]for k in mm]))
def rvec(xj,g,n,Ts,R=None,RJ=None):
    return Matrix([xj**(j+1)/(j+1)+g*(Ts[j].subs(x,xj)if hasattr(Ts[j],'subs')else Ts[j])
                   for j in range(n)]+([]if R is None else [g*R[j].subs(x,xj)for j in RJ]))
O=Q(0);I=Q(1)
ss=list(map(Q,[0,1,2,3]));gh=[O,Q(1,6),Q(1),Q(2)]
A=[[O],[Q(1,2),Q(1,2)]]
Ts=[O,O,x]
A.append(list(rowMat(ss[:3],3).inv()*rvec(ss[2],gh[2],3,Ts)))
A.append(list(rowMat(ss[:3],3).inv()*rvec(ss[3],gh[3],3,Ts))+[O])
def scal(j):
    return fit(ss[1:],[(vv-t**(j+1)/(j+1))/g for vv,t,g in zip(out(A,ss,j)[1:],ss[1:],gh[1:])])
def mr(j):
    return fit(ss[1:],[v/g for v,g in zip(out(A,ss,j,gh)[1:],gh[1:])])
T3=scal(3);Ts.append(T3)
R1=mr(1)

# Moving only the fourth proper height pays the newly required cubic R0.
q=symbols('q')
ss.append(Q(4));gh.append(q)
M0=rowMat(ss,4,gh,[1]);D0=rvec(Q(4),q,4,Ts,{1:R1},[1])
assert cancel(M0.det()-8*(6*q-19))==0
A.append(list((M0.inv()*D0).applyfunc(cancel)))
Ts.append(scal(4));R2=mr(2);R0=mr(0)
assert Poly(R0,x).degree()<=3
at=Q(5);ss.append(at);gh.append(z)
p0=19251675*q**4-192202740*q**3+639582048*q**2-701365248*q-26411008
P=Poly(p0,q)
assert P.is_irreducible
assert P.count_roots(-oo,Q(56,17))==1 and P.count_roots(Q(56,17),Q(145,44))==1
rt=CRootOf(p0,1)
K=QQ.algebraic_field(rt)
height=-Q(25760501,40958883)-Q(47286154183,2839815888)*q+Q(79443571115,7572842368)*q*q-Q(45728432325,30291369472)*q**3
aa=K.from_sympy(rt)
def qeval(expr):
    acc=K.zero
    for v in Poly(expr,q).all_coeffs():
        acc=acc*aa+K.from_sympy(v)
    return acc
def lift(v):
    expr=cancel(v.subs(z,height)) if hasattr(v,'subs') else Q(v)
    n,d=expr.as_numer_denom()
    return qeval(n)/qeval(d)
M=rowMat(ss,5,gh,[1,2])
Y=rvec(at,z,5,Ts,{1:R1,2:R2},[1,2])
from itertools import combinations
LL=[[lift(v)for v in r]for r in M.tolist()]+[[lift(v)for v in gh]]
DD=[lift(v)for v in Y]+[lift(z*R0.subs(x,at))]
dm=lambda x:DomainMatrix(x,(len(x),len(x[0])),K)
assert dm(LL).rank()==6 and dm([r+[t]for r,t in zip(LL,DD)]).rank()==6
for js in combinations(range(8),6):
    MM=dm([LL[j]for j in js])
    if MM.det()==K.zero:continue
    rhs=dm([[DD[j]]for j in js])
    rr=(MM.inv()*rhs).to_list()
    break
assert all(sum(v*t[0]for v,t in zip(r,rr))==d for r,d in zip(LL,DD))
# A separate common cubic quotient of the two augmented determinants
# is spurious: over each real root the full physical system fails.
bad=46944*q**3-673332*q**2+2988221*q-4164608
assert Poly(bad,q).count_roots(-oo,oo)==3
raw_ll=M.tolist()+[gh]
raw_rhs=list(Y)+[z*R0.subs(x,at)]
for j in range(3):
    rbad=CRootOf(bad,j); KK=QQ.algebraic_field(rbad); ab=KK.from_sympy(rbad)
    def ff(v):
        num,den=cancel(v.subs(z,4*q-Q(49,6))).as_numer_denom()
        def v0(t):
            a0=KK.zero
            for v1 in Poly(t,q).all_coeffs():
                a0=a0*ab+KK.from_sympy(v1)
            return a0
        return v0(num)/v0(den)
    Lx=[[ff(v)for v in row]for row in raw_ll]; Dx=list(map(ff,raw_rhs))
    assert DomainMatrix(Lx,(8,6),KK).rank()==6
    assert DomainMatrix([r+[t]for r,t in zip(Lx,Dx)],(8,7),KK).rank()==7
print("three spurious cubic head roots excluded by full actual augmented rank")
A=[list(map(lift,r))for r in A]+[[v[0]for v in rr]]
print("literal sixth: isolated quartic head, live full-column pivot and true cubic R0 read")
# Calibrate only the two remaining degree-four ratios, over the same field.
import poly as P1
X=[K.zero,K.one]
xs=list(map(lift,ss));gs=list(map(lift,gh))
O,I=K.zero,K.one
def vec(j):return [I if not j else t**j for t in xs]
def marked(j):return [v*t for v,t in zip(vec(j),gs)]
def evals(j):return [P1.read(r,vec(j))for r in A]
def mrc(j):
    return P1.inter(xs[1:],[P1.read(r,marked(j))/h for r,h in zip(A[1:],gs[1:])])
def lc(p):
    pol=Poly(p,x)
    return [lift(pol.nth(i))for i in range(pol.degree()+1)] if p!=0 else [O]
T=[lc(v)for v in Ts]
T.append(P1.inter(xs[1:],[(vv-t**6/6)/g for vv,t,g in zip(evals(5)[1:],xs[1:],gs[1:])]))
R=[lc(R0),lc(R1),lc(R2),mrc(3)]
assert T[3][0]!=O and R[1][0]!=O and len(R[0])<=4
assert all(v!=O for v in gs[1:])
n=0
for row,t,g in zip(A,xs,gs):
    for j,pol in enumerate(T):
        assert P1.read(row,vec(j))==t**(j+1)/(j+1)+g*P1.ev(pol,t)
        n+=1
    for j,pol in enumerate(R):
        assert P1.read(row,marked(j))==g*P1.ev(pol,t)
        n+=1
assert n==60 and gs[0]==O and T[2]==X
print("60 exact scalar and marked equations in the grade-correct cubic-R0 prefix")
