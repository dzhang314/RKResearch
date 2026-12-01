"""Exact shared-final outer interpolation without coefficient archives."""
from flint import fmpz,fmpz_poly
from math import comb,factorial
from multiprocessing import get_context
from pathlib import Path
import runpy

def coeff(f):
  q=f.to_dict();m,d=f.degrees()
  return [fmpz_poly([q.get((j,k),0)for k in range(d+1)])for j in range(m+1)]
def ev(j):
  A=fmpz_poly([f(j)for f in U]); B=fmpz_poly([f(j)for f in V])
  assert A.degree()==nu and B.degree()==nv
  return j,int(A.resultant(B))
def interpolate(A,B,nworkers):
 global U,V,nu,nv
 assert A.degrees()==(108,168) and B.degrees()==(48,72)
 U,V=map(coeff,(A,B))
 nu,nv=len(U)-1,len(V)-1
 bound=nu*B.degrees()[1]+nv*A.degrees()[1]
 assert bound==15840
 offset=-(bound//2); N=bound
 use=list(range(offset,offset+N+1))
 assert len(use)==15841 and use[0]==-7920 and use[-1]==7920
 assert all(U[-1](j) and V[-1](j) for j in use)
 print('exact signed integer interpolation: 15841 legal samples from -7920 through 7920')
 val=[]
 if nworkers:
   with get_context('fork').Pool(nworkers) as pool:
      for j,y in pool.imap_unordered(ev,use,chunksize=6):
         val.append((j,y))
         if len(val)%2000==0:print('exact integer samples',len(val),flush=True)
 else:
   for j in use:val.append(ev(j))
 assert len(val)==bound+1
 val.sort()
 assert [j for j,y in val]==use
 local=[]
 for j,y in val:
    i=j-offset
    c=comb(N,i)*(-1)**(N-i)
    local.append((fmpz_poly([-j,1]),fmpz_poly([fmpz(y)*c])))
 val=[]
 while len(local)>1:
    nxt=[]
    for j in range(0,len(local)-1,2):
       a,u=local[j];b,v=local[j+1]
       nxt.append((a*b,u*b+v*a))
    if len(local)%2:nxt.append(local[-1])
    local=nxt
 Q,r=divmod(local[0][1],fmpz_poly([fmpz(factorial(N))]))
 assert r.is_zero() and Q.degree()<=bound
 for j in (offset-1,offset+N+1):
    assert U[-1](j) and V[-1](j)
    assert Q(j)==ev(j)[1]
 assert Q.degree()==15840 and Q.height_bits()==44994
 print('signed resultant degree 15840, coefficient height 44994 bits, external exact matches')
 Q=Q//Q.content()
 return Q

def build():
    return runpy.run_path(str(Path(__file__).resolve().parent.parent/
        'erk12-twenty-f8-movable-old-shared-spine'/'verify.py'))['build']()
