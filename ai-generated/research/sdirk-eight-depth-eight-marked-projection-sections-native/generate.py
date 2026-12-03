"""Emit kernel-replayable original section certificates, without reducing a physical diagonal."""
import argparse
from pathlib import Path
from arithmetic import work,places
D=work();out={}
ap=argparse.ArgumentParser();ap.add_argument('--emit',type=Path);ap.add_argument('--check',type=Path);args=ap.parse_args()
ns='RKResearch.Certified.Graded.DepthEight.MarkedProjection';pre='SDIRK8MarkSec'
base='open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n'
def lit(p):return '['+','.join(str(int(c))for c in p)+']'
def arr(n,ps):
 return 'def '+n+' : ℕ→ZP\n'+''.join('  | '+str(i)+'=>'+lit(p)+'\n'for i,p in enumerate(ps))+'  | _=>[]\n'
def file(n,im,b,t=()):
 out[pre+n]='module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n'for i in im)+''.join('import Mathlib.Tactic.'+i+'\n'for i in t)+'\n@[expose] public section\nnamespace '+ns+'\n'+base+b.strip()+'\n\nend '+ns+'\n'
def norm(p):return sum(abs(int(y)) for y in p)
def bnd(w):
 h=w.bit_length();return '(2^'+str(h)+')'if h<=256 else str(1<<h)
digits='0123456789AB';pl={'E':'.early','C':'.central','L':'.late'}
for tag in places:
 for x0 in [3,4]:
  nm=tag+str(x0);A=D[tag,x0];m,p,u,v,res=(A[n]for n in ['m','k','u','v','res'])
  P='p'+nm;U='u'+nm;V='v'+nm;R='r'+nm;L='(lin '+str(x0)+')'
  file(nm+'Data',['SDIRK8MarkedSectionCertificate'],arr(P,p)+'\n'+arr(U,u)+'\n'+arr(V,v)+'\ndef '+R+' : ZP := '+lit(res))
  for off in [0,4,8]:
   t='variable {K : Type*} [Field K]\n'
   for i in range(off,off+4):
    norm0=sum(norm(m[j])*norm(u[i-j]) for j in range(4)if 0<=i-j<9)+sum(norm(p[j])*norm(v[i-j])for j in range(10)if 0<=i-j<3)+(norm(res)if i==0 else 0)
    tar=R if i==0 else '[]';name=nm+'Row'+digits[i]
    t+=f'''
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem packed{name} : equalCheck {bnd(norm0)} (wordRow {L} {U} {P} {V} {i}) (.atom {tar})=true := by decide

theorem actual{name} (g : K) : rowValue (values g {L}) (values g {U}) (values g {P}) (values g {V}) {i}={('IntegerPolyRootReplay.eval '+R+' g'if i==0 else '0')} :=
  (rowSpec{digits[i]} g {L} {U} {P} {V}).symm.trans (eq_of_packed g packed{name})
'''
   file(nm+'Rows'+str(off//4),[pre+nm+'Data'],t)
  for off in [0,5]:
   t=''
   for j in range(off,off+5):
    val=lambda ps:sum((j**i)*a for i,a in enumerate(ps))
    vd,va,vb,cc,ic,ci,ii=[norm(val(A['w'][w]))for w in places[tag]]
    norm0=vd*vd*cc+vd*(va*ic+vb*ci)+va*vb*ii+norm(val(p))
    t+=f'''
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packed{nm}Pt{j} : equalCheck {bnd(norm0)} (gateAt {pl[tag]} {x0} {j}) (.atom (fix10 {j} {P}))=true := by decide
'''
   file(nm+'Points'+str(off//5),[pre+nm+'Data'],t)
  t=f'''
theorem good{nm} {{K : Type*}} [Field K] [CharZero K] (g : K)
    (nz : IntegerPolyRootReplay.eval {R} g*IntegerPolyRootReplay.eval (lin {x0} 3) g≠0) :
    (projection {pl[tag]} g).eval {x0}≠0 := by
  suffices H : (projection {pl[tag]} g).eval (({x0}:ℤ):K)≠0 by simpa only [Int.cast_ofNat] using H
  apply good_section {pl[tag]} {x0} g {P} {U} {V} {R} nz
  · apply fit_gate
    intro i
    fin_cases i
'''+''.join('    · exact eq_of_packed g packed'+nm+'Pt'+str(i)+'\n' for i in range(10))+f'''  · intro y
    exact collect_rows y (values g {L}) (values g {U}) (values g {P}) (values g {V}) (IntegerPolyRootReplay.eval {R} g)
      '''+' '.join('(actual'+nm+'Row'+digits[i]+' g)'for i in range(12))
  file(nm+'Good',[pre+nm+'Rows'+str(i)for i in range(3)]+[pre+nm+'Points'+str(i)for i in range(2)],t,['FinCases'])
 p,q=D[tag,3],D[tag,4];z=D[tag];a,b,m,goal=[z[j]for j in ['left','right','scale','goal']]
 an='alpha'+tag;bn='beta'+tag
 file(tag+'GuardData',[pre+tag+'3Data',pre+tag+'4Data'],
      'def '+an+' : ZP := '+lit(a)+'\n\ndef '+bn+' : ZP := '+lit(b)+'\n\ndef goal'+tag+' : ZP := '+lit(goal))
 norm0=norm(a)*norm(p['res'])*norm(p['m'][3])+norm(b)*norm(q['res'])*norm(q['m'][3])+m
 expr=f'(.plus (.times (.atom {an}) (.times (.atom r{tag}3) (.atom (lin 3 3)))) (.times (.atom {bn}) (.times (.atom r{tag}4) (.atom (lin 4 3)))))'
 t=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem packedGuard{tag} : equalCheck {bnd(norm0)} {expr} (.atom goal{tag})=true := by decide

theorem live{tag} {{K : Type*}} [Field K] [CharZero K] (g : K) (ng : g≠0) :
    IntegerPolyRootReplay.eval r{tag}3 g*IntegerPolyRootReplay.eval (lin 3 3) g≠0 ∨
    IntegerPolyRootReplay.eval r{tag}4 g*IntegerPolyRootReplay.eval (lin 4 3) g≠0 := by
  by_cases h : IntegerPolyRootReplay.eval r{tag}3 g*IntegerPolyRootReplay.eval (lin 3 3) g=0
  · refine Or.inr (fun z=>?_)
    have e:=eq_of_packed g packedGuard{tag}
    change IntegerPolyRootReplay.eval {an} g*(IntegerPolyRootReplay.eval r{tag}3 g*IntegerPolyRootReplay.eval (lin 3 3) g)+
      IntegerPolyRootReplay.eval {bn} g*(IntegerPolyRootReplay.eval r{tag}4 g*IntegerPolyRootReplay.eval (lin 4 3) g)=IntegerPolyRootReplay.eval goal{tag} g at e
    have target : IntegerPolyRootReplay.eval goal{tag} g=(({m}:ℤ):K)*g^18:=by
      simp only [goal{tag},IntegerPolyRootReplay.eval]
      push_cast
      ring
    rw [h,z,mul_zero,mul_zero,add_zero,target] at e
    exact (mul_ne_zero (Int.cast_ne_zero.mpr (by decide)) (pow_ne_zero 18 ng)) e.symm
  · exact Or.inl h'''
 file(tag+'Guard',[pre+tag+'GuardData'],t,['Ring'])
if args.emit:args.emit.mkdir(parents=True,exist_ok=True)
for n,t in out.items():
 if args.emit:(args.emit/(n+'.lean')).write_text(t)
 if args.check:assert (args.check/(n+'.lean')).read_text()==t,n
print(len(out),'section modules, 6 complete section identities, 60 marked integer interpolation nodes, 3 original full leading-coefficient guards')
