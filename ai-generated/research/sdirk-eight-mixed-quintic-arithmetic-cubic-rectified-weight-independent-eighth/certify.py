"""Unpaid coprime polynomial identity in the degree-24 primitive arithmetic terminal field."""
from arith import *
from flint import fmpz
from hashlib import sha256
import os
PL=[(1129,926,238,672),(1783,79,191,1650)]
def check(m,v,uu,gg):
 V=primitive();assert fmpz(m).is_prime() and (2*v*v-1)%m==0 and (uu**3-4*uu**2-uu+2)%m==0 and NP(hz,m)(gg)==0 and NP(hz,m).derivative()(gg)!=0 and (3*uu*uu-8*uu-1)%m
 assert int(ev(V,m,gg,uu)[0])==v
def data(m,F,G):
 assert F.degree()==G.degree()==12;h,a,b=F.xgcd(G);assert h==1 and F*a+G*b==1
 cs=[[int(y) for y in z.coeffs()] for z in (F,G,a,b)];f0,g0,aa,bb=map(ZP,cs);arr=(f0*aa+g0*bb-1).coeffs();assert all(x>=0 and x%m==0 for x in arr);cs.append([int(x//m) for x in arr]);print('complete paired-product parents and degree-preserving Bezout',m,int(F.leading_coefficient()),int(G.leading_coefficient()),sha256(repr(cs).encode()).hexdigest(),flush=True);return cs
def lean(out):
 name='SDIRK8GenuineMixedQuinticArithmeticCubicEighth';s='''module

public import Init

/-! Two original degree-twelve paired-product obstructions, without a terminal-derivative hypothesis. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticArithmeticCubicEighth
def radix : Nat := 1 <<< 64
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f g a b t : List Nat) : Bool :=
  decide (f.length = 13 ∧ g.length = 13 ∧ 0 < f.getLast! ∧ 0 < g.getLast! ∧ a.length ≤ 12 ∧ b.length ≤ 12 ∧ t.length ≤ 25) &&
  [f,g,a,b].all (fun z => z.all (fun k => decide (k < p))) &&
  t.all (fun k => decide (1+p*k < radix)) &&
  decide (25*(p-1)^2 < radix) &&
  pack f * pack a + pack g * pack b == 1+p*pack t
'''
 for j,(m,cs) in enumerate(out):
  z='first' if j==0 else 'second'
  for i,v in zip('fgabt',cs):s+='def '+z+i+' : List Nat := ['+', '.join(map(str,v))+']\n'
  s+='theorem '+z+'Empty : gate '+str(m)+' '+' '.join(z+i for i in 'fgabt')+' = true := by decide\n'
 return name,s+'end RKCert.Portable.'+name+'\nend\n'
def store(out,emit=False):
 name,s=lean(out);fp=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if emit:fp.write_text(s)
 else:assert fp.read_text()==s
def main():
 f,g=src();out=[]
 for m,v,u0,gg in PL:
  check(m,v,u0,gg);out.append((m,data(m,ev(f,m,gg,u0),ev(g,m,gg,u0))))
 store(out,os.environ.get('RK8_EMIT')=='1');print('no physical cubic fifth on the arithmetic opening; coprime and shared ordinary cases included',flush=True)
if __name__=='__main__':main()
