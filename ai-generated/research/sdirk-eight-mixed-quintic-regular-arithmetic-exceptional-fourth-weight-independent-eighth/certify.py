from fourth import *
from flint import fmpz
import os
from hashlib import sha256
PL={1:[(977,106,754,767),(5023,849,3020,3327)],2:[(977,106,754,518),(5023,849,3020,1548)]}
def gate(j,m,v,u,s,F,G):
 assert fmpz(m).is_prime() and (2*v*v-1)%m==0 and (u**3-4*u*u-u+2)%m==0 and (3*u*u-8*u-1)%m;assert ((s-2+2*v) if j==1 else 17*s*s-17*(6+8*v)*s+237+380*v)%m==0 and (j==1 or (2*s-6-8*v)%m);assert (F.degree(),G.degree())==(100,157);h,a,b=F.xgcd(G);assert h==1 and F*a+G*b==1;ls=[[int(z) for z in p.coeffs()] for p in (F,G,a,b)];ff,gg,aa,bb=map(ZP,ls);w=(ff*aa+gg*bb-1).coeffs();assert all(x>=0 and x%m==0 for x in w);ls.append([int(x//m) for x in w]);print('genuine fourth factor and original two terminal degree units, Bezout',j,m,v,u,s,int(F.leading_coefficient()),int(G.leading_coefficient()),sha256(repr(ls).encode()).hexdigest(),flush=True);return ls
def lean(data):
 name='SDIRK8GenuineMixedQuinticArithmeticExceptionalFourth';s='''module

public import Init

/-! Original degree-(100,157) arithmetic exceptional-fourth obstruction at two places of each field. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticArithmeticExceptionalFourth
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f g a b t : List Nat) : Bool :=
  decide (f.length = 101 ∧ g.length = 158 ∧ 0 < f.getLast! ∧ 0 < g.getLast! ∧ a.length ≤ 157 ∧ b.length ≤ 100 ∧ t.length ≤ 258) &&
  [f,g,a,b].all (fun z => z.all (fun k => decide (k < p))) &&
  t.all (fun k => decide (1+p*k < radix)) &&
  decide (258*(p-1)^2 < radix) &&
  pack f * pack a + pack g * pack b == 1+p*pack t
'''
 for j,m,ls in data:
  n='fourth'+str(j)+'Place'+str(m)
  for i,z in zip('fgabt',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'Empty : gate '+str(m)+' '+' '.join(n+i for i in 'fgabt')+' = true := by decide\n'
 return name,s+'end RKCert.Portable.'+name+'\nend\n'
def store(data,emit=False):
 n,s=lean(data);p=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if emit:p.write_text(s)
 else:assert p.read_text()==s
def main():
 data=[]
 for j in (1,2):
  f,h=Actual(j).all()
  for m,v,u,s in PL[j]:data.append((j,m,gate(j,m,v,u,s,sv(f,m,v,u,s,3),sv(h,m,v,u,s,3))))
 store(data,os.environ.get('RK8_EMIT')=='1');print('all arithmetic fixed-fourth exceptional embeddings excluded from the regular noncubic silent-eighth sector',flush=True)
if __name__=='__main__':main()
