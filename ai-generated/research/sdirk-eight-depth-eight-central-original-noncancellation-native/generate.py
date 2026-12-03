"""Emit native scalar identities, each with its univariate packing and field interpretation."""
import argparse
from pathlib import Path
from arithmetic import work,G,Z
from circuits import E,O,ij,h,a,b,c,s,p,x,program,ms,mp,mx,mt,offLead,determinant
ap=argparse.ArgumentParser();ap.add_argument('--emit',type=Path);ap.add_argument('--check',type=Path);args=ap.parse_args()
D=work(False);src={};N='RKResearch.Certified.Graded.DepthEight.CentralSecant';P='SDIRK8CentralSecant'
hdr='open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead\n'
fg='variable {K : Type*} [Field K]\n'
def unit(name,im,body,tacs=()):
    src[name]='module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n' for i in im)+''.join('import Mathlib.Tactic.'+i+'\n' for i in tacs)+'\n@[expose] public section\nnamespace '+N+'\n'+hdr+body.strip()+'\n\nend '+N+'\n'
def lit(q):return '['+','.join(str(int(y)) for y in q)+']'
def array(k,L):return 'def '+k+' : ℕ→ZP\n'+''.join(f'  | {j} => {lit(t)}\n' for j,t in enumerate(L))+'  | _ => []\n'
def atom(n):return (f'(f {n[1:]})' if n.startswith('f') else n)
def V(t):return t.target(atom)
def triple(ts):return '⟨'+','.join(ts)+'⟩'
def cname(q):return {'sec':'sec','diag':'on','two':'quad'}[q]
def params(q):return 'h a b' if q=='two' else 'h a b c'
def coeff(k):return 'f '+str(k)
def fmt(z,p):return '+'.join(f'f {k}*{z}^{i}*{p}^{j}' for k,(i,j) in enumerate(ij))
body=fg+'''
def lh (g : K) (i : ℕ) := eval (L i) g
def gx : ZP := [0,1]
theorem gx_value (g : K) : eval gx g=g := by simp [gx,eval]
theorem integer_value (g : K) (n : ℤ) : eval [n] g=(n:K) := by simp [eval]

def cubicForm (f : ℕ→K) (s p : K) := '''+fmt('s','p')+'''

theorem head_value [CharZero K] (g x : K) : headL g x=value3 (lh g 0) (lh g 1) (lh g 2) (lh g 3) x := by
  dsimp only [headL,hor4,values,lh,value3]
  ring
'''
unit(P+'Foundation',['GradedAffineCubicSecants','SDIRK8CentralOriginalSystem'],body,['Ring'])
for n in [2,3]:
    code='f'+str(n)
    body=array(code,D['F'+str(n)])+'\n'+fg+f'''
theorem model{n} (g s p : K) : cubicForm (values g {code}) s p=phi{n} g s p := by
  simp only [cubicForm,values,{code},IntegerPolyRootReplay.eval,phi{n}]
  push_cast
  ring
'''
    unit(P+'Model'+str(n),[P+'Foundation'],body,['Ring'])
for q in ['sec','diag','two']:
    nm=cname(q);t=nm+'Row';r,w=program(q)
    if q=='two':
        xx='x 0';con='(hz : h+a*x+b*x^2=0)';basis='(2*x) (x*x)';factors='b^5'
    elif q=='diag':
        xx='x (x*x)';con='(hz : value3 h a b c x=0)';basis='(2*x) (x*x)';factors='c^4'
    else:
        xx='s p';con='(e : Secant h a b c s p)';basis='s p';factors='c^2'
    body=fg+f'\ndef {t} ({params(q)} : K) (f : ℕ→K) : Triple K :=\n  '+triple(list(map(V,r))+(['0'] if q=='two' else []))+'\n'
    body+=f'''
set_option maxHeartbeats 2600000 in
theorem {nm}_reduction ({params(q)} '''+('s p' if q=='sec' else 'x')+f''' : K) (f : ℕ→K) {con} :
    aff ({t} {params(q)} f) {xx}={factors}*cubicForm f {basis} := by
  dsimp only [aff,{t},cubicForm]
'''
    if q=='diag':body+='  unfold value3 at hz\n'
    body+='  linear_combination '+'+'.join('('+V(k)+')*'+j for k,j in zip(w,['e.ss','e.sp','e.pp'] if q=='sec' else ['hz']))+'\n'
    unit(P+nm.title()+'Reduction',[P+'Foundation'],body,['LinearCombination','Ring'])
v=V(offLead())
exp='+'.join(f'(f {k})*(b*s)^{i}*(b*p)^{j}*b^{3-i-j}' for k,(i,j) in enumerate(ij))
body=fg+f'''
def dropForm (h a b : K) (f : ℕ→K) := {v}

theorem drop_secant {{h a b s p : K}} (e : Secant h a b 0 s p) :
    b*s= -a ∧ b*p=h := by
  constructor
  · linear_combination e.ss
  · linear_combination e.sp

theorem drop_reduction (h a b s p : K) (f : ℕ→K) (bs : b*s= -a) (bp : b*p=h) :
    dropForm h a b f=b^3*cubicForm f s p := by
  have e : b^3*cubicForm f s p={exp} := by unfold cubicForm;ring
  rw [e,bs,bp]
  unfold dropForm
  ring

theorem quadratic_minor {{h a b x z t : K}} (hz : h+a*x+b*x^2=0) (hr : z+t*x=0) :
    z*(b*z-a*t)-t*(0-h*t)=0 := by
  have e : (0-h*t)+(b*z-a*t)*x=0 := by
    linear_combination b*x*hr-t*hz
  linear_combination (b*z-a*t)*hr-t*e
'''
unit(P+'LeadingReduction',[P+'Foundation'],body,['LinearCombination','Ring'])
from packed import build
build(D,unit)
if args.emit:args.emit.mkdir(parents=True,exist_ok=True)
for n,txt in src.items():
    txt='\n'.join(line.rstrip() for line in txt.splitlines())+'\n'
    if args.emit:(args.emit/(n+'.lean')).write_text(txt)
    if args.check:assert (args.check/(n+'.lean')).read_text()==txt,n
print('native source modules reconstructed:',len(src))
