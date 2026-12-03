"""Regenerate both exact symmetric forms and the shorter two-hop rooted-word calibration."""
import argparse
from functools import cache
from math import comb,factorial
from pathlib import Path
import sympy as s
ap=argparse.ArgumentParser();ap.add_argument('--emit',type=Path);ap.add_argument('--check',type=Path);args=ap.parse_args()
g,x,y,z,p=s.symbols('g x y z p');src={};pre='SDIRK8Central'
ns='RKResearch.Certified.Graded.DepthEight.CentralPower'
def wrap(n,imports,body,tacs=()):
    src[n]='module\n\n'+''.join('public import RKCert.ReviewedNative.'+m+'\n' for m in imports)+''.join('import Mathlib.Tactic.'+m+'\n' for m in tacs)+'\n@[expose] public section\nnamespace '+ns+'\n'+body.strip()+'\n\nend '+ns+'\n'
def ln(e):return str(s.expand(e)).replace('**','^').replace(' ','')
@cache
def word(w,n):
    if not w:return s.Rational(1,n)
    h,tail=w[0],w[1:]
    if h=='N':return s.expand(word(tail,n+1)/n-g*word(tail,n))
    return s.expand(word(tail,n+1)-(x if h=='X' else y)*word(tail,n))
for n,w in [('MM','NXNNYN'),('MH','NXNNNN'),('HM','NNNNYN'),('HH','NNNNNN')]:
    vs=' '.join(['g']+(['x'] if 'X'in w else [])+(['y'] if 'Y'in w else []))
    rr=s.Poly(40320*word(w,1),*s.symbols(vs,seq=True));assert all(c.is_Integer for c in rr.coeffs())
    w0=','.join('.hop g' if h=='N' else '.mark '+h.lower() for h in w)
    body=f'''open ShiftedWords
variable {{K : Type*}} [Field K]
def twoRead{n} ({vs} : K) : K := {ln(rr.as_expr())}

set_option maxHeartbeats 1400000 in
theorem twoWord{n} [CharZero K] ({vs} : K) : 40320*model [{w0}] 1=twoRead{n} {vs} := by
  norm_num [model,twoRead{n}]
  ring'''
    wrap(pre+'TwoWord'+n,['GradedShiftedWordMoments'],body,['NormNum','Ring'])
def profile(x):return s.Matrix([2*g*g*x*x*(x-1),-2*g*x*(2*x-1)*(x-2),(x-1)**2*(x-2)])
def uni(q):
    a=list(reversed(s.Poly(q,g).all_coeffs()));v=str(a[-1])
    for c in reversed(a[:-1]):v=f'({c}+g*{v})'
    return v
for r in [2,3]:
    B=s.Matrix(3,3,lambda i,j:s.expand(sum(comb(r,k)*(-g)**(r-k)*s.Rational(10080*factorial(i)*factorial(j),factorial(i+j+k+1)) for k in range(r+1))))
    expr=(profile(y).T*B*profile(x))[0];d=s.Poly(expr,x,y).as_dict()
    assert all(d[j,k]==d[k,j] for j,k in d)
    spl=s.expand(sum(coef*p**k*([1,z,z*z-2*p,z**3-3*z*p][j-k]) for (j,k),coef in d.items() if j>=k))
    assert s.expand(spl.subs({z:x+y,p:x*y},simultaneous=True)-expr)==0
    co=s.Poly(spl,z,p).as_dict()
    assert all(i+j<=3 for i,j in co) and max(s.Poly(a,g).degree() for a in co.values())<=4+r
    st=['('+uni(a)+')*z^'+str(i)+'*p^'+str(j) for (i,j),a in sorted(co.items())]
    body=f'''variable {{K : Type*}} [Field K]

def phi{r} (g z p : K) : K := '''+'+\n  '.join(st)
    wrap(pre+'Form'+str(r),['SDIRK8MiddleMomentMatrix'],body)
    if r==2:
        rows='\n'.join('def mrow%d (g : K) : Triple K := ⟨%s⟩'%(j,','.join(ln(a) for a in B.row(j))) for j in range(3))
        wrap(pre+'TwoMatrix',['SDIRK8MiddleMomentMatrix'],'open ThreeCoordinateKernel QuadraticKernel\nvariable {K : Type*} [Field K]\n\n'+rows+'''

def gramTwo (g x y : K) :=
  let u:=profile g x
  dot ⟨dot (mrow0 g) u,dot (mrow1 g) u,dot (mrow2 g) u⟩ (profile g y)''')
    target='gramTwo' if r==2 else 'rawCubic'
    expands=['gramTwo','mrow0','mrow1','mrow2'] if r==2 else ['rawCubic','signal','row0','row1','row2']
    wrap(pre+'Symmetry'+str(r),[pre+'Form'+str(r),pre+'TwoMatrix' if r==2 else 'SDIRK8MiddleCubicRealization'],f'''open ThreeCoordinateKernel QuadraticKernel
variable {{K : Type*}} [Field K]

set_option maxHeartbeats 1500000 in
theorem symmetric{r} (g x y : K) : {target} g x y=phi{r} g (x+y) (x*y) := by
  dsimp only ['''+','.join(expands+['profile','dot','phi'+str(r)])+''']
  ring''',['Ring'])
wrap(pre+'TwoRealization',['GradedStrictPowerWord',pre+'TwoMatrix']+[pre+'TwoWord'+u for u in ['MM','HM','MH','HH']],'''open ThreeCoordinateKernel QuadraticKernel ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K]

private def form (a e b f i j k l : K) := (-b)*(a*i-e*j)-f*(a*k-e*l)

private theorem scaled (d g t u : K) (w : List (Letter K)) :
    d*trace g t u w=form (slope g t) (feedCoefficient g t) (slope g u) (feedCoefficient g u)
    (d*model (frontMark g t++(w++dualMark g u)) 1) (d*model (twiceHop g++(w++dualMark g u)) 1)
    (d*model (frontMark g t++(w++twiceHop g)) 1) (d*model (twiceHop g++(w++twiceHop g)) 1) := by
  unfold trace form
  ring

set_option maxHeartbeats 1800000 in
theorem two_model [CharZero K] (g x y : K) :
    40320*trace g (g*x) (g*y) (strictN g 2)=g^6*gramTwo g x y := by
  rw [scaled]
  change form _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g,.hop g,.hop g] 1)=_
  rw [twoWordMM,twoWordHM,twoWordMH,twoWordHH]
  dsimp only [form,slope,feedCoefficient,twoReadMM,twoReadHM,twoReadMH,twoReadHH,gramTwo,mrow0,mrow1,mrow2,profile,dot]
  ring''',['Ring'])
if args.emit:args.emit.mkdir(parents=True,exist_ok=True)
for n,t in src.items():
    if args.emit:(args.emit/(n+'.lean')).write_text(t)
    if args.check:assert (args.check/(n+'.lean')).read_text()==t,n
print('both integral moment matrices from the original beta coefficients; symmetry checked as exact polynomial identities in g,x,y')
print('four full-length source words for the two-hop sandwich; generated',len(src),'native modules')
