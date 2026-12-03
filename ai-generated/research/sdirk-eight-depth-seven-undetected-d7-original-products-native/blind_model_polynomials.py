"""Universal rational bivariate original-word and ordinary rooted-square evaluations."""
from pathlib import Path
import argparse,math
from itertools import product
import sympy as s
g,x,T=s.symbols('g x T')
def expand(p):return s.expand(p)
def integ(p):
 q=s.Poly(expand(p),T)
 return expand(sum(a/(1+j) for (j,),a in q.terms()))
def shift(p):return expand(s.integrate(p,T)-g*p)
def repeat(p,n):
 for _ in range(n):p=shift(p)
 return p
def read_symbols():
 z=(3*x-g)/2;q=(T-x)*repeat(1,2);v=repeat(1,3);out=[]
 for k in range(5):
  vals=[]
  for m in range(3):
   name=f'M{m}{k}';expr=integ((T-g)**m*(T-x)*(T-z)*(T-(1-g))**k)
   lhs=f'markModel (markList g x (zThree g x) {m} {k})'
   vals.append((name,expr,lhs,'markModel,markList,zThree,ShiftedWords.model,List.replicate_succ'))
  out.append((f'Marks{k}',vals))
 for k in range(2):
  vals=[]
  for a,b in ((0,0),(0,1),(1,1)):
   p,u=(q,v)[a],(q,v)[b];n=f'Q{a}{b}{k}';expr=integ(p*u*(T-(1-g))**k)
   w=('(cutWord g x)','(tallWord g)')
   lhs=f'ShiftedProbes.pairTrace {w[a]} {w[b]} (signedWord g {k})'
   vals.append((n,expr,lhs,'ShiftedProbes.pairTrace,ShiftedProbes.expand,ShiftedWords.model,tallWord,cutWord,signedWord,run3,from2,ShiftedWords.markCode,List.replicate_succ'))
  out.append((f'Pair{k}',vals))
 out.append(('Scales',[(f'C{i}',expand(40320**2*integ(p)),lhs,'coeff0,coeff1,scalar,flow,affine,mass,Nat.factorial,run3,run4,from2') for i,p,lhs in [(0,repeat(1,7),'coeff0 g'),(1,repeat(q,4),'coeff1 g x')]]))
 return out
def coeffs(expr):
 p=s.Poly(expr,g,x);den=math.lcm(*(int(v.q) for v in p.coeffs()))
 return den,[[int(den*p.coeff_monomial(g**i*x**j)) for j in range(int(p.degree(x))+1)] for i in range(int(p.degree(g))+1)]
def nested(row,var,add,mul,const):
 r=None
 for v in reversed(row):
  if v is None:continue
  if r is None:r=v
  else:r=add(v,mul(var,r))
 return r
def prepare(expr,gval,xval,constant,add,mul,inv):
 den,rows=coeffs(expr)
 def trim(xs):
  while xs and not xs[-1]:xs=xs[:-1]
  return xs
 out=[]
 for row in rows:
  row=trim(row)
  vals=[constant(v) for v in row]
  out.append(nested(vals,xval,add,mul,constant) if vals else constant(0))
 n=nested(out,gval,add,mul,constant)
 return n if den==1 else mul(n,inv(den))
def text(expr):
 return prepare(expr,'g','x',lambda c:str(c) if c>=0 else '('+str(c)+')',lambda a,b:'('+a+'+'+b+')',lambda a,b:'('+a+'*'+b+')',lambda d:'(1/'+str(d)+')')
def make(out):
 p='SDIRK8BlindModel'
 for page,ss in read_symbols():
  w='''module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K] [CharZero K]
'''
  for n,e,lhs,extra in ss:
   expr=text(e)
   w+='\ndef f'+n+' (g '+('x' if 'x' in expr else '_x')+' : K) : K := '+expr+'\n'
   w+=f'\nset_option maxHeartbeats 2000000 in\ntheorem eq{n} (g x : K) : {lhs}=f{n} g x := by\n  norm_num [f{n},{extra}]\n  ring\n'
  w+='\nend RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models\n'
  if page=='Scales':w=w.replace('[Field K] [CharZero K]','[Field K]')
  (out/(p+page+'.lean')).write_text(w)
 print(len(read_symbols()),'model pages from exact rational polynomial integration')
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--emit',type=Path,required=True);v=a.parse_args();make(v.emit)
