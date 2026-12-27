"""Exact rank fixtures for the polynomial read-module lemma."""
import sympy as S
X=S.Symbol('X')
def degree(p):
    return S.Poly(p,X).degree()
def linear_matrix(exprs,variables):
    return S.Matrix([[S.expand(e).coeff(v) for v in variables] for e in exprs])
def coeffs(p):
    return S.Poly(p,X).all_coeffs()

def grade_dimension(reads,shifts,g):
    cols=[(i,k) for i,w in enumerate(shifts) for k in range(g-w+1)]
    if not cols:return 0
    rows=[[E[row,i]*z**k for i,k in cols] for z,E in reads for row in range(E.rows)]
    return len(cols)-S.Matrix(rows).rank()

def correction_dimension(B,D,reads,bounds=None,keep_reads=True):
    e=degree(D);d=B.cols
    if e==0:return 0
    slots=[(i,k) for i in range(d) for k in range(e if bounds is None else max(0,min(e,bounds[i]+1)))]
    if not slots:return 0
    v=S.symbols(f'v:{len(slots)}')
    r=S.Matrix([sum(q*X**k for q,(j,k) in zip(v,slots) if i==j) for i in range(d)])
    qr=[S.div(p,D,X) for p in B*r]
    eqs=[c for q,r0 in qr for c in coeffs(r0)]
    if keep_reads:
        q=S.Matrix([a for a,b in qr])
        for z,E in reads:eqs.extend(E*q.subs(X,z))
    return len(v)-linear_matrix(eqs,v).rank()

def run(B,reads,shifts,grades,D):
    P=S.prod((X-z)**E.rows for z,E in reads)
    d=B.cols;e=degree(D)
    assert S.cancel(B.det()/(P*D)).is_number and B.det()!=0
    assert sum(grades)-sum(shifts)==degree(P)+e
    assert all(E*B.subs(X,z)==S.zeros(E.rows,d) for z,E in reads)
    assert correction_dimension(B,D,reads)==e
    for g in range(8):
        count=sum(max(0,g-j+1) for j in grades)
        c=correction_dimension(B,D,reads,[g+e-j for j in grades])
        assert count+c==grade_dimension(reads,shifts,g),(B,D,g,count,c)
    return e

# Two-coordinate DIRK-shaped shifts: complete labels at 0,1,2
# and one independent linear read at 3,4.
# Explicit diagonal basis after an invertible constant row change
# preserving the weighted coordinate grades.
P=X*(X-1)*(X-2);R=P*(X-3)*(X-4)
B=S.diag(R,P)
reads=[(z,S.eye(2)) for z in (0,1,2)]+[(z,S.Matrix([[1,0]])) for z in (3,4)]
assert run(B,reads,[0,3],[5,6],S.Integer(1))==0
# Rank-three, single and repeated rows. Mix the coordinates with
# an invertible constant matrix, so reads need not be coordinate axes.
T=S.Matrix([[1,2,1],[0,1,3],[0,0,1]])
B0=T*S.diag(X*(X-1),X-1,X-2)
Ti=T.inv()
reads=[(0,Ti[:1,:]),(1,Ti[:2,:]),(2,Ti[2:,:])]
for D in (S.Integer(1),X-1,X+2,(X-1)**2,X**2+1,(X-1)*(X+2)):
    B=B0*S.diag(D,1,1)
    e=run(B,reads,[0,0,0],[2+degree(D),1,1],D)
    if D==X-1:
        assert correction_dimension(B,D,reads,keep_reads=False)==2
        assert e==1
print('Saturated weighted rank-two and six rank-three excess fixtures; all grade dimensions 0..7 and shared-clock derivative guard passed.')
