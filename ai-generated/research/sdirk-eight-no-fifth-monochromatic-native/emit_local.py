from clock_traces import rules,coords,Q,G,zr,mod,trees
from itertools import combinations
from math import prod
from collections import Counter
from pathlib import Path
from flint import fmpz_poly as Z
import os
S=Path(os.environ['RK_GENERATOR_TARGET'])
def save(n,imps,body):
 name='RKResearch.Certified.Graded.IntegralWord.LocalRead'
 (S/(n+'.lean')).write_text('module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n' for i in imps)+'\n@[expose] public section\nnamespace '+name+'\nopen SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight\n\n'+body.strip()+'\n\nend '+name+'\n')
arr=lambda p:'['+','.join(map(str,p))+']'
site=lambda w:'e'+w[0]+'p'+w[1]
words=sorted({w for w,_ in rules})
templates={}
for a,k,l,d in combinations(range(1,7),4):
 for left,right,which in [((a,),(l,),'ac'),((a,),(d,),'ad'),((k,),(d,),'bd'),((a,),(l,d),'acd'),((a,k),(d,),'abd')]:
  key=(''.join(map(str,left)),''.join(map(str,right)));templates.setdefault(key,(''.join(map(str,(a,k,l,d))),which))
coordtag={t:'v'+str(j) for j,t in enumerate(coords)};coordtag[None]='vZero'
read=lambda t:(Z(coords[t].numer()),int(coords[t].denom())) if t is not None else (Z([]),1)
names={q:'r'+str(i) for i,q in enumerate(rules)}
b='''
structure Entry where
  t : Tri ZP
  i : ℕ
  j : ℕ
  k : ℕ
  early : List ℕ
  late : List ℕ

def padded (u : Bi ZP) : Tri ZP := ⟨u,⟨[],[],[],[]⟩⟩
def actual {K : Type*} [Zero K] (v : ℕ→K) (n : ℕ) : K := if n=0 then 0 else v n
def genuine {K : Type*} [Field K] (g : K) (v : ℕ→K) (e : Entry) :=
  (onTri (fun p:ZP=>eval p g) e.t).eval
    ⟨actual v e.i,1⟩ ⟨actual v e.j,1⟩ ⟨actual v e.k,1⟩=0

def scheduled {K : Type*} [Field K] (g : K) (clock : ℕ→K) (e : Entry) :=
  covariance 7 g (e.early.map (fun r=>(r,clock r))) (e.late.map (fun r=>(r,clock r)))=0
'''
for w in words:
 t,k=templates[w];n=site(w);ls=w[0];rs=w[1]
 slots=list(ls+rs)+(['0'] if len(ls+rs)==2 else [])
 b+='\ndef '+n+' : Entry := ⟨'+('padded ' if len(ls+rs)==2 else '')+'s'+t+'.'+k+','+','.join(slots)+','+arr(ls)+','+arr(rs)+'⟩\n'
b+='\ndef entries : List Entry := ['+','.join(site(w)for w in words)+']\n\n'
for t,n in sorted(coordtag.items(),key=lambda v:v[1]):
 p,d=read(t);b+='def '+n+' : ClockValue := ⟨'+arr(p)+','+str(d)+'⟩\n'
save('SDIRK8NinthLocalEntries',['SDIRK8NinthLocalRule','SDIRK8CutTensorData','SDIRK8FiveMarkNinth'],b)
def physical(w):
 t,k=templates[w];n=site(w);ls,rs=w;a=list(t);s,q=ls+rs,(ls+rs).ljust(3,'0')
 im='covariance,mask0_0,mask'+ls+'_'+rs+',mask'+ls+'_0,mask0_'+rs
 if len(s)==2:
  fin='bil';h='(bil_hom g '+' '.join(s)+').coefficients';f='matrixBi (bil g '+' '.join(s)+')';get='onBi';pad='padded '
 else:
  fin='leftTri' if len(ls)==2 else 'rightTri';h='('+fin+'_hom g '+' '.join(s)+').tensor_eval';f='tensor3 ('+fin+' g '+' '.join(s)+')';get='onTri';pad=''
 b='theorem bridge'+n+' {K : Type*} [Field K] [CharZero K] (g : K) (c : ℕ→K) (h : scheduled g c '+n+') : genuine g c '+n+' := by\n'
 b+='  have co : '+get+' (fun p:ZP=>eval p g) s'+t+'.'+k+'='+f+' := by\n'
 b+='    have e:=congrArg Sheet.'+k+' (eval_leaves g '+' '.join(t)+')\n    rw [material'+t+'] at e\n    exact e\n'
 b+='  change (onTri (fun p:ZP=>eval p g) ('+pad+'s'+t+'.'+k+')).eval '+' '.join('⟨'+('0' if j=='0'else 'c '+j)+',1⟩' for j in q)+'=0\n'
 if len(s)==2:
  b+='  change (1:K)*(onBi (fun p:ZP=>eval p g) s'+t+'.'+k+').eval ⟨c '+s[0]+',1⟩ ⟨c '+s[1]+',1⟩+(0:K)*_=0\n  rw [one_mul,zero_mul,add_zero,co,← '+h+']\n'
 else:b+='  rw [co,'+h+']\n'
 b+='  change covariance 7 g ['+','.join('('+j+',c '+j+')'for j in ls)+'] ['+','.join('('+j+',c '+j+')'for j in rs)+']=0 at h\n'
 b+='  simpa only ['+im+','+fin+'] using h\n'
 return b
for i in range(4):
 b='\n'.join(physical(w) for w in words[i*8:(i+1)*8])
 save('SDIRK8NinthPhysicalWords'+str(i),['SDIRK8NinthLocalEntries','SDIRK8CutTensorMaterialA','SDIRK8CutTensorMaterialB','SDIRK8CutTensorMaterialC','SDIRK8PhysicalMarkMasks'],b)
one=Z([1]);zero=Z([])
cellData={}
for (w,ctx),(code,branches) in rules.items():
 ranks=tuple(map(int,w[0]+w[1]));N=len(ranks);nl=len(w[0]);orig=mod.wm.covariance(ranks,range(nl),range(nl,N))
 free=[j for j in range(N) if ctx[j]=='*'];opts={ranks.index(u):t for u,t in branches}
 vals={j:read(t) for j,t in enumerate(ctx) if t!='*'};co={}
 for mask,a in sorted(orig.items()):
  key=tuple((mask>>j)&1 for j in free)
  val=a*prod((p if mask>>j&1 else d for j,(p,d) in vals.items()),start=one)
  co[key]=co.get(key,zero)+val
 lead=co[(1,)*len(free)];god,inv,_=Q(lead).xgcd(G);assert god==1
 args=[(j in free,opts[j] if j in free else ctx[j]) for j in range(N)]+([(False,None)] if N==2 else [])
 cellData[w,ctx]=lead,Z(inv.numer()),int(inv.denom()),args
for j in range((len(rules)+7)//8):
 b=''
 for key in list(rules)[8*j:8*j+8]:
  w,ctx=key;lead,inv,den,args=cellData[key];n=names[key]
  b+='def '+n+' : Rule := ⟨'+site(w)+'.t,'+','.join('⟨'+str(f).lower()+','+coordtag[t]+'⟩' for f,t in args)+','+arr(lead)+','+arr(inv)+','+str(den)+'⟩\n\n'
  b+='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 2000000 in\ntheorem checked'+n+' : '+n+'.checked=true := by decide\n\n'
 save('SDIRK8NinthClockRules'+str(j).zfill(2),['SDIRK8NinthLocalEntries'],b)
if __name__=='__main__':
 print('29 physical word identities in four pages; 120 original local rules in 15 pages')
