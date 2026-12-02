"""Emit all 188 shared scalars and one representative true transpose-domain gate."""
from closure import *
from hashlib import sha256
from pathlib import Path
HERE=Path(__file__).resolve().parent;SRC=HERE.parents[1]/'lean/RKCert/ReviewedNative';NS='RKResearch.Certified.SDIRK9DualFitPilot'
def nat(n):return '0x'+format(int(n),'x')
def intg(n):return ('-'if n<0 else '')+nat(abs(n))
def li(xs):return '['+','.join(xs)+']'
def st(n):return 'a'+str(n)
start=f"\n@[expose] public section\n\nnamespace {NS}\nopen RKResearch.Certified.CubicTowerProductGate\n\n"
rawsource={}
def emit(name,s,save):rawsource[name]=s
def build(sv=False):
 v,d=main()
 name='SDIRK9DualFitPilotData';s='module\n\npublic import RKCert.ReviewedNative.CubicTowerProductGate\n'+start
 for j,(h,*arr)in enumerate(v.tab):s+=f'def {st(j)} : Atom := ⟨{nat(h)},'+','.join(li(map(intg,a))for a in arr)+'⟩\n'
 s+=f'\ndef modulus : IntegerPolyRootReplay.ZP := {li(map(intg,D))}\ndef multiplier : Nat := {nat(PAY)}\n'
 s+="""
structure Window where
  n : Nat
  bits0 : Nat
  bits1 : Nat
  bits2 : Nat
  terms : List Term

def Window.ok (g : Window) : Bool :=
  decide (0<g.n) && (g.terms.all (goodDen g.n) &&
    covered multiplier 8 modulus (clear g.n g.terms) g.bits0 g.bits1 g.bits2)

theorem Window.vanishes {K : Type*} [Field K] [CharZero K] (g : Window)
    (x z : K) (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0)
    (h : g.ok = true) : listValue g.terms x z=0 := by
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp hc
  exact of_covered _ _ _ _ _ _ _ _ _ _ hx hz (of_decide_eq_true hp) (by decide +kernel) hd ht
"""
 for nm,xs,den,bits in d:
  s+=f'def g_{nm} : Window := ⟨{nat(den)},'+','.join(str(i)for i,n in bits)+','+li(f'⟨{intg(c)},{st(a)},{st(b)}⟩'for c,a,b in xs)+'⟩\n'
 s+=f'\nend {NS}\n';emit(name,s,sv)
 cost=lambda gate:sum(i*n for i,n in gate[3])
 hard=max((g for g in d if g[0].startswith('actual_')),key=cost)
 nm=hard[0];data='module\n\npublic import RKCert.ReviewedNative.SDIRK9DualFitPilotData\n'+start
 data+='set_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n'
 data+=f'theorem hardestChecked : g_{nm}.ok = true := by decide +kernel\n'
 data+=f'\ntheorem hardestVanishes {{K : Type*}} [Field K] [CharZero K] (x z : K)\n    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :\n    listValue g_{nm}.terms x z=0 := g_{nm}.vanishes x z hx hz hardestChecked\n\nend {NS}\n';emit('SDIRK9DualFitPilotHardest',data,sv)
 print('hardest actual target',nm,'three radix/term pairs',hard[3],'out of',len(d),'original nontrivial scalar windows')

import re
root=Path(__file__).resolve().parent.parents[1]/'lean/RKCert/ReviewedNative';P='SDIRK9DualFitPilot';ns='RKResearch.Certified.'+P
build();s=rawsource[P+'Data'];c=rawsource[P+'Hardest'];ln=s.splitlines(keepends=True);a={int(re.match(r'def a([0-9]+) :',l)[1]):l for l in ln if re.match(r'def a[0-9]+ :',l)}
g={l.split(' ')[1]:l for l in ln if l.startswith('def g_')};g0=next(i for i in g if i+'.ok ='in c);refs=lambda line:sorted(set(map(int,re.findall(r'\ba([0-9]+)\b',line))))
head=s.split('def a0 :')[0];base=s[s.index('def modulus :'):s.index('def g_')];end='\nend '+ns+'\n'; priority=refs(g[g0]);groups=[[]];k=0
for j in priority+[i for i in a if i not in priority]:
 if k+len(a[j])>700000:groups.append([]);k=0
 groups[-1].append(j);k+=len(a[j])
out={}
for i,ids in enumerate(groups):
 tag=P+'Atoms'+str(i).zfill(2);out[tag]=head+''.join(a[j]for j in ids)+(base if i==0 else '')+end
mapping={j:i for i,ids in enumerate(groups)for j in ids};heads=lambda imports:'module\n\n'+''.join('public import RKCert.ReviewedNative.'+x+'\n'for x in imports)+'\n@[expose] public section\n\nnamespace '+ns+'\nopen RKResearch.Certified.CubicTowerProductGate\n\n'
def mk(keys,name):
 sel=sorted({0}|{mapping[j]for k in keys for j in refs(g[k])});t=heads([P+'Atoms'+str(i).zfill(2)for i in sel])+''.join(g[k]for k in keys)+'\nset_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n'
 for k in keys:
  t+=f'theorem check_{k} : {k}.ok = true := by decide +kernel\n'
  t+=f'theorem zero_{k} {{K : Type*}} [Field K] [CharZero K] (x z : K)\n    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0) :\n    listValue {k}.terms x z=0 := {k}.vanishes x z hx hz check_{k}\n\n'
 out[name]=t+end
mk([g0],P+'HardAxis')
for name,t in out.items():
 if name not in (P+'Atoms00',P+'Atoms01',P+'HardAxis'):continue
 f=root/(name+'.lean')
 if '--emit' in sys.argv:f.write_text(t)
 else:assert f.read_text()==t
 print(name,len(t.encode()),sha256(t.encode()).hexdigest())
print('hardest axis',g0,'over',len(priority),'atoms, shards',sorted({mapping[j]for j in priority}),'total atoms',len(a),'all original field windows',len(g))
