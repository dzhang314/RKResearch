from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import permutations
from flint import fmpz_mpoly_ctx as ZC
R=Path(__file__).resolve().parent;o=SourceFileLoader('verticalPencil',str(R.parent/'sdirk-eight-depth-nine-no-vertical-ends/pencil.py')).load_module()
def det(m):
 return sum(((-1)**sum(i>j for a,i in enumerate(x)for j in x[a+1:]))*prod(m[i][j]for i,j in enumerate(x))for x in permutations(range(len(m))))
from math import prod
def raw(g,u,v,a,d):
 E=o.pairs(g,u,a);O=o.pairs(g,v,d)
 def mat(w):return [[o.integral(x if w=='I'else o.C(x)if w=='C'else o.N(x,g),y)for x in E]for y in O]
 B,K,T=map(mat,'ICN')
 def mixed(A,T):return A[0][0]*T[1][1]+T[0][0]*A[1][1]-A[0][1]*T[1][0]-T[0][1]*A[1][0]
 return [det(T),mixed(B,T),mixed(K,T)]
def core(g,u,v):
 p00=raw(g,u,v,0,0);pa=raw(g,u,v,1,0);pd=raw(g,u,v,0,1);pt=raw(g,u,v,1,1)
 P=list(zip(p00,[b-a for a,b in zip(p00,pa)],[c-a for a,c in zip(p00,pd)],[q-b-c+a for a,b,c,q in zip(p00,pa,pd,pt)]))
 co=[(-1)**j*det([t[:j]+t[j+1:]for t in P])for j in range(4)]
 return co,P
