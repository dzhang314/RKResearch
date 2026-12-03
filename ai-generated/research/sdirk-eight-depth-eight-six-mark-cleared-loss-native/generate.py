"""Regenerate the six cleared two-mark controls from the original terminal word rule."""
import argparse
from itertools import combinations
from pathlib import Path
import sympy as sy

ap=argparse.ArgumentParser();ap.add_argument('--emit',type=Path);ap.add_argument('--check',type=Path);args=ap.parse_args()
g,N=sy.symbols('g N');T=sy.symbols('a b c d e');src={}
ns='RKResearch.Certified.Graded.DepthEight.LostHead'

def wrap(n,imports,body):
    src[n]='module\n\n'+''.join('public import RKCert.ReviewedNative.'+a+'\n' for a in imports)+'import Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.Ring\n\n@[expose] public section\nnamespace '+ns+'\nopen ShiftedWords\nvariable {K : Type*} [Field K]\n\n'+body.strip()+'\n\nend '+ns+'\n'

def lin(d):
    # With the true N at the fifth slot, these one- and two-mark
    # readings have no constant term in the terminal variable N.
    f=sy.Integer(1)
    for k in reversed(range(5)):
        a=d.get(k,'N')
        if a=='N':f=N*f
        if a=='C':f=(1-g-N)*f-(N+g)**2*sy.diff(f,N)
    p=sy.Poly(f,N);assert p.nth(0)==0 and p.degree()<=5
    return sum(sy.factor(p.nth(j))*T[j-1] for j in range(1,6))

def lean(p):
    import re
    return re.sub(r'\b[a-e]\b',lambda h:'t.'+h.group(),str(p)).replace('**','^').replace(' ','').replace('t.t.','t.')

def actual(d):
    return '['+','.join('.mark (c '+str(k)+')' if k in d else '.hop g' for k in range(5))+']'

for i in range(4):
    I=str(i);raw=lean(lin({i:'C'}));name='SDIRK8LostSingle'+I
    wrap(name,['SDIRK8LostTallControls'],f'''def u{I} (g : K) (t : Tall K) := {raw}

set_option maxHeartbeats 1600000 in
theorem single{I} [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (oneSite {I})) z 0=u{I} g (origins g z)-c {I}*(origins g z).d := by
  change scan {actual([i])} z 0=_
  norm_num [scan,bump,origins,u{I}]
  ring

theorem single_zero{I} [CharZero K] {{g : K}} {{c : Fin 4→K}} {{z : ℕ→K}} {{q : Fin 4}}
    (l : LegalZeros g z c q) (ok : q≠{I}) : u{I} g (origins g z)-c {I}*(origins g z).d=0 := by
  rw [←single{I}]
  exact l _ (by simp [oneSite,ok])''')

for i,j in combinations(range(4),2):
    I,J=str(i),str(j);P=I+J
    v,ic,ci=(lin({i:a,j:b}) for a,b in [('C','C'),('I','C'),('C','I')])
    u,w=lin({i:'C'}),lin({j:'C'});a,b,c,d,e=T
    S=a*d*d-2*b*c*d+c**3;R=-c*d*d+2*g*c*c*d+2*g*g*c**3-3*g*g*b*c*d-4*g*b*d*d
    assert sy.expand((d*d*v-d*(u*ic+w*ci)+u*w*c).subs(e,0)-(4-j)*(g*g*R+(2-i)*g**4*S))==0
    strs=[f'def {k}{P} (g : K) (t : Tall K) := {lean(q)}' for k,q in [('v',v),('x',ic),('y',ci)]]
    name='SDIRK8LostPair'+P
    body='\n'.join(strs)+f'''

set_option maxHeartbeats 2400000 in
theorem pair{P} [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (twoSites {I} {J})) z 0=v{P} g (origins g z)-c {I}*x{P} g (origins g z)-
      c {J}*y{P} g (origins g z)+c {I}*c {J}*(origins g z).c := by
  change scan {actual([i,j])} z 0=_
  norm_num [scan,bump,origins,v{P},x{P},y{P}]
  ring

set_option maxHeartbeats 2400000 in
theorem contraction{P} (g : K) (t : Tall K) (base : t.e=0) :
    t.d^2*v{P} g t-t.d*(u{I} g t*x{P} g t+u{J} g t*y{P} g t)+u{I} g t*u{J} g t*t.c=
      {4-j}*(g^2*rTest g t+{2-i}*(g^4*sTest t)) := by
  simp only [u{I},u{J},v{P},x{P},y{P},sTest,rTest,base]
  ring

theorem control{P} [CharZero K] {{g : K}} {{z : ℕ→K}} {{c : Fin 4→K}} {{q : Fin 4}}
    (l : LegalZeros g z c q) (base : (origins g z).e=0) (a : q≠{I}) (b : q≠{J}) :
    {4-j}*(g^2*rTest g (origins g z)+{2-i}*(g^4*sTest (origins g z)))=0 := by
  rw [←contraction{P} _ _ base]
  apply remove_two_clocks (single_zero{I} l a) (single_zero{J} l b)
  rw [←pair{P}]
  exact l _ (by simp [twoSites,a,b])'''
    wrap(name,['SDIRK8LostSingle'+I,'SDIRK8LostSingle'+J],body)

if args.emit:args.emit.mkdir(parents=True,exist_ok=True)
for n,s in src.items():
    if args.emit:(args.emit/(n+'.lean')).write_text(s)
    if args.check:assert (args.check/(n+'.lean')).read_text()==s,n
print('ten native source files: four individual marks and six clock pairs from terminal scalar differentiation')
print('all six original index-dependent expressions reduce to the same two cubics at zero final tall read; no division by a word reading')
