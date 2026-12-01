"""Ordinary monomials for the head rank; independent literal rooted words for the original long determinant."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpq_poly as Q,fmpz_poly as Z
from math import factorial
from itertools import permutations
from functools import reduce
from operator import mul
import json
D=Path(__file__).resolve().parent
op=SourceFileLoader('longRankLiteralControl',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module()
def det(m):
 a=0
 for p in permutations(range(len(m))):
  n=reduce(mul,(r[j] for r,j in zip(m,p)),1);a+=(-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p)))*n
 return a
def run():
 z=Z([0,1]);f=json.loads((D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/factors.json').read_text())['factors']['D9']
 for v in range(10):
  h=op.front(z,v);D9=sum(int(n)*z**i*v**j for i,j,n in f);w=lambda s:sum(a*op.rd(z,k+s)for k,a in h);K=[[w(i+j+'NNN')for j in 'NCI']for i in 'NCI'];assert det(K)==-21504*z**4*v**3*(v-1)**2*(v-2)*D9
  L=w('NNNNN');sch=[[L*K[i][j]-K[i][0]*K[0][j]for j in (1,2)]for i in (1,2)];assert det(sch)==L*det(K)
 print('ten whole integer-gamma sections verify every v coefficient of the literal rooted three-by-three and two-by-two determinants')
 fp=json.loads((D/'profiles.json').read_text());X=Q([0,1]);n=lambda z:z.integral()-z
 for x in (0,1,2,3):
  R=n(n(n(Q([1]))));U=(X-1-x)*n(n(Q([1])));cs=[R,U,n(R),n(U),X*U];M=[[r[i]*factorial(i)for i in range(5)]for r in cs];assert det(M)==-8
  assert [[int(t)for t in row]for row in M]==[[int(Z(c)(x))for c in row]for row in fp['rows']]
 print('ordinary-monomial integration recovered every column; all four complete short-shift sections give the constant determinant -8')
if __name__=='__main__':run()
