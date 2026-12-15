#!/usr/bin/env python3
"""Exact grade-nine bank and constant-word perturbation of the partial fixture."""
from pathlib import Path
from runpy import run_path
from sys import argv
from itertools import combinations
import sympy as S
from sympy.polys.matrices import DomainMatrix

fixture=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name('dirk14-active-eigen-countermodel.py')
F=run_path(str(fixture))
A,c,b,d = (F[k] for k in ('A','ccol','bcol','dcol'))
B=S.diag(*b)
C=S.diag(*c)
n=len(c)
one=S.ones(n,1)
lam=S.Rational(1,3); delta=S.Rational(1,162); sigma=A[1,1]
P3=c.applyfunc(lambda x:x**3); P4=c.applyfunc(lambda x:x**4)
nu=((A*P3)[18]-P4[18]/4)/delta
a=A*d-sigma*d
q=A*P3-P4/4-nu*d
G=S.Matrix.hstack(a,q)
assert a[1]==a[18]==q[1]==q[18]==0
def modular(matrix,p):
    assert all(int(x.q)%p for x in matrix)
    return [[int(matrix[i,j].p)*pow(int(matrix[i,j].q),-1,p)%p
             for j in range(matrix.cols)] for i in range(matrix.rows)]
prime=next(p for p in [101,103,107,109,113,127,131,137,139,149,151,157,1009]
           if all(int(x.q)%p for k in range(6) for x in G.T*B*C**k*G)
           and any(int(x.p)%p for x in G.T*B*G))
print('six clocked fourth-profile Grams mod',prime)
for k in range(6): print(k,modular(G.T*B*C**k*G,prime))
assert G.T*B*G != S.zeros(2)

# V is supported before all rows of U.  V^T kills all degree-two profiles,
# and reads d,c^3 as independent coordinates, normalized to the identity.
pre=list(range(5))
reads=S.Matrix.hstack(one,c,c.applyfunc(lambda x:x**2),d,P3).T[:,pre]
short=reads.inv()[:,3:]
V=S.zeros(n,2)
for k,i in enumerate(pre):
    V[i,0],V[i,1]=short[k,0],short[k,1]
assert V.T*S.Matrix.hstack(one,c,c.applyfunc(lambda x:x**2),d,P3)==S.zeros(2,3).row_join(S.eye(2))

# U annihilates every reflected word through grade four, plus BA's two
# fourth-profile columns, and is zero at all active/terminal/dead sites.
allowed=[i for i in range(5,18) if i != 10]
words=[b]
grade=[b]
for _ in range(4):
    grade=[T*x for x in grade for T in (A.T,C)]
    words.extend(grade)
wordmat=S.Matrix.hstack(*words).T[:,allowed]
ob=wordmat.col_join((B*G).T[:,allowed])
red,piv=DomainMatrix.from_Matrix(ob).rref(method='GJ')
null=DomainMatrix.from_Matrix(ob).nullspace().to_Matrix()
assert ob*null.T==S.zeros(ob.rows,null.rows)
trial=[]
for row in range(null.rows):
    vec=S.zeros(n,1)
    leading=next(x for x in null[row,:] if x!=0)
    for k,i in enumerate(allowed):
        vec[i]=null[row,k]/leading
    trial.append(vec)
U=None
for v,w in combinations(trial,2):
    candidate=S.Matrix.hstack(v,w)
    if (candidate.T*B*candidate).det()!=0:
        U=candidate
        break
assert U is not None
H=U.T*B*U
assert U.T*B*G==S.zeros(2)
assert all(U.T*w==S.zeros(2,1) for w in words)
print('perturbation rectangle rows', [i+1 for i in allowed], 'columns', [i+1 for i in pre])
print('late-variable word-annihilator rank',wordmat.rank(),
      'rank after fourth-profile rows',len(piv),'free dimensions',null.rows)
print('nondegenerate two-direction Gram rank',H.rank())
as_sym=lambda X:S.Matrix([X[0,0],X[0,1],X[1,1]])
changes=[]
for i in range(2):
    for j in range(2):
        T=S.zeros(2); T[i,j]=1
        changes.append(as_sym(T.T*H+H*T))
rank=S.Matrix.hstack(*changes).rank()
assert rank==3
print('fourth-profile Gram differential rank on constant-word family',rank)

# One exact nontrivial member. All word values through grade eight are
# unchanged by the marked-word argument proved in the companion note.
M=S.Matrix([[1,2],[3,5]])
A1=A+U*M*V.T
assert all(A1[i,j]==0 for i in range(n) for j in range(n) if j>i)
assert [A1[i,i] for i in range(n)]==[A[i,i] for i in range(n)]
assert A1[:,10]==A[:,10] and A1[19,:]==A[19,:] and A1[18,:]==A[18,:]
assert A1*one==A*one and A1*c==A*c and A1*c.applyfunc(lambda x:x*x)==A*c.applyfunc(lambda x:x*x)
assert all(A1.T*B*y==A.T*B*y for y in [one,c,c.applyfunc(lambda x:x*x),d])
G1=S.Matrix.hstack(A1*d-sigma*d,A1*P3-P4/4-nu*d)
assert G1==G+U*M
assert G1.T*B*G1-G.T*B*G==M.T*H*M
assert G1.T*B*G1!=G.T*B*G
print('explicit member preserves active/cubic/terminal/tap guards and changes the grade-nine Gram')
