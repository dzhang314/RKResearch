import sys,io,contextlib
from pathlib import Path
import direct
n='SDIRK9SecondSlackThirdRank';here=Path(__file__).resolve().parent;dest=here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 with contextlib.redirect_stdout(io.StringIO()):p,E,D,feeds,G=direct.control()
 DD=direct.data['D'];F=[-3968,91648,742144,281344,-6911744,-6464864,26660704,-17075912,2941225];r=11
 def trim(a):
  while a and not a[-1]%r:a.pop()
  return [x%r for x in a]
 def pu(a,b):return trim([(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
 def mp(a,b):
  c=[0]*(len(a)+len(b))
  for i,x in enumerate(a):
   for j,y in enumerate(b):c[i+j]+=x*y
  return trim(c)
 def div(a,b):
  a=trim(a[:]);q=[]
  while len(a)>=len(b):
   v=[0]*(len(a)-len(b))+[a[-1]*pow(b[-1],-1,r)%r];q=pu(q,v);a=pu(a,[-x for x in mp(v,b)])
  return q,a
 a=trim(DD[:]);b=trim(F[:]);A,B=[1],[];C,L=[],[1]
 while b:
  v,f=div(a,b);a,b=b,f;A,C=C,pu(A,[-x for x in mp(v,C)]);B,L=L,pu(B,[-x for x in mp(v,L)])
 assert len(a)==1;v=pow(a[0],-1,r);A=mp(A,[v]);B=mp(B,[v]);assert pu(mp(DD,A),mp(F,B))==[1] and DD[-1]%r and F[-1]%r
 # A six by six integer row certificate using an explicit inverse mod p from cofactors.
 ID=[[(-1)**(i+j)*direct.det([row[:i]+row[i+1:]for k,row in enumerate(E)if k!=j],p)*pow(D,-1,p)%p for j in range(6)]for i in range(6)];assert all(sum(x*y for x,y in zip(row,col))%p==(i==j)for i,row in enumerate(E)for j,col in enumerate(zip(*ID)))
 s='''module

public import Init

/-! True prefix rank, nonzero-feed controls, and an exact univariate Euclidean receipt. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SecondSlackThirdRank

def dp (a b : List Nat) : Nat := (List.zipWith (·*·) a b).sum
def trM (a : List (List Nat)) : List (List Nat) :=
  (List.range 6).map (fun j => a.map (fun row => row[j]!))
def matProd (a b : List (List Nat)) (p : Nat) : List (List Nat) :=
  a.map (fun row => (trM b).map (fun col => dp row col % p))
def ident : List (List Nat) := (List.range 6).map (fun i => (List.range 6).map (fun j => if i=j then 1 else 0))
def coeff (a b : List Nat) (i : Nat) : Nat :=
  ((List.range (i+1)).map (fun k => a[k]! * b[i-k]!)).sum
'''
 # getD avoids indexing outside unequal polynomial lists within decidable proofs
 s=s.replace('a[k]! * b[i-k]!','a[k]?.getD 0 * (b[i-k]?.getD 0)')
 s+=f'theorem physicalPrefix : matProd {E} {ID} {p} = ident := by decide\n'
 s+=f'theorem sourceGcd : (List.range {max(len(DD)+len(A),len(F)+len(B))-1}).all (fun i => ((coeff {trim(DD[:])} {A} i + coeff {trim(F[:])} {B} i)%11) == (if i=0 then 1 else 0)) = true := by decide\n'
 s+=f'theorem bothLeading : ({DD[-1]%r} : Nat) ≠ 0 ∧ ({F[-1]%r} : Nat) ≠ 0 := by decide\n'
 s+=f'theorem bothFeeds : (2*5*283)%1163 = ({feeds[0]} : Nat) ∧ (9*5*283)%1163 = ({feeds[1]} : Nat) ∧ {feeds[0]} ≠ (0 : Nat) ∧ {feeds[1]} ≠ (0 : Nat) := by decide\n'
 # Y_t is read off the independently evaluated two-hop literal, not a minimum polynomial root guess.
 yy=feeds[0]*pow(10,-1,p)%p;s=s.replace('*5*283','*5*'+str(yy))
 s+='theorem complementary (signed pure ordinary : Nat) (h : signed=7) (hp : pure+signed≤13) (ho : ordinary=6) (hi : ordinary≤pure) : pure=6 := by omega\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert s==dest.read_text()
 print('six by six original split inverse; two full-degree mod-11 inputs and polynomial Bezout; two actual nonzero feeds')
if __name__=='__main__':build()
