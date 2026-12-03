"""Emit bounded native shards solely from the audited, original Q[g,Y] witness."""
from pathlib import Path
import argparse,json,lzma,hashlib
r=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args()
out=a.out or r.parents[1]/'lean/RKCert/ReviewedNative'
raw=lzma.decompress((r.parent/'sdirk-eight-nine-chain-lost-six-nodal-rational/witness.json.xz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='0967cd4361d4291d278ecd3013651f61d31dc7238195fd7479ddfcc4de8e5765'
def write(name,imports,body,tools=()):
    src='module\n\n'+''.join('public import RKCert.ReviewedNative.'+j+'\n'for j in imports)+''.join('import Mathlib.Tactic.'+j+'\n'for j in tools)+ '\n@[expose] public section\nnamespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal\nopen ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n\n'+body.strip()+'\n\nend RKResearch.Certified.Graded.DepthNine.OrdinaryNodal\n'
    path=out/(name+'.lean')
    if a.out:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(src)
    else:assert path.read_text()==src,path
    names.append(name)
def pp(row):return '['+','.join(map(str,row))+']'
def seq(n,t):
    return 'def '+n+' : Seq\n'+''.join(f'  | {i}=>{pp(v)}\n'for i,v in enumerate(t)if v)+'  | _=>[]\n'
def smalls(rows):return {(i,j):v for j,r in enumerate(rows)for i,v in enumerate(r)if v}
def prod(a,b):
    c={}
    for (i,j),x in a.items():
        for (k,l),y in b.items():c[i+k,j+l]=c.get((i+k,j+l),0)+x*y
    return c
def minus(a,b):return {k:v for k in a.keys()|b.keys()if(v:=a.get(k,0)-b.get(k,0))}
def unpack(t):
    a,b=map(max,zip(*t));return [[t.get((i,j),0)for i in range(max((i for i,k in t if k==j),default=-1)+1)]for j in range(b+1)]
def bound(t):return [[sum(map(abs,r))for r in p]for p in t]
def bs(q):return sum(map(abs,q))
needed=['NormNum','Ring']
names=[]
for C in json.loads(raw):
    u=C['u'];prefix='SDIRK8Nodal';hname=prefix+'Input'+str(u);shape='(2*g)'if u==1 else 'g'
    def lab(k,j):return f'q{u}_{k}{j}'
    def qv(k,j):return f'valQ g y {lab(k,j)}'
    def v(minor):return f'valWide g y minor{u}_{minor}'
    Q=C['q'];p=[smalls(q)for row in Q for q in row]
    # AT-CR, AS-BR, BT-CS
    pairs=[(0,5,2,3),(0,4,1,3),(1,5,2,4)]
    H=[unpack(minus(prod(p[j],p[k]),prod(p[l],p[m])))for j,k,l,m in pairs]
    d='\n'.join(seq(lab(k,j),Q[k][j])for k in range(2)for j in range(3))
    d+='\n'+'\n'.join(seq(f'minor{u}_{i}',q)for i,q in enumerate(H))+'\n'+seq(f'critical{u}',C['r'])
    write(hname,['SDIRK8NineNodalReadDefinitions',f'SDIRK8ShortPencilData{u}'],d)
    for k in (0,1):
        s=f'''variable {{K : Type*}} [Field K] [CharZero K]

set_option maxHeartbeats 2300000 in
theorem actual_moment{u}{k} (g y d : K) :
    gridMoment {shape} d g (g*y) {k}=quadratic ({qv(k,0)}) ({qv(k,1)}) ({qv(k,2)}) d := by
  simp [gridMoment,grid,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,quadratic,
    valQ,hor3,values,{lab(k,0)},{lab(k,1)},{lab(k,2)},IntegerPolyRootReplay.eval]
  ring'''
        # Pure arithmetic holds even in positive characteristic: no inverse appears.
        s=s.replace('[Field K] [CharZero K]','[Field K]')
        write(prefix+f'Moment{u}{k}',[hname],s,needed)
    qs=[qv(k,j)for k in range(2)for j in range(3)]
    d='variable {K : Type*} [Field K]\n\n'
    for i,(e,f,l,m)in enumerate(pairs):
        labs=','.join(sorted(set(lab(j//3,j%3)for j in (e,f,l,m))))
        d+=f'''set_option maxHeartbeats 1100000 in
theorem spacing_minor{u}{i} (g y : K) :
    ({qs[e]})*({qs[f]})-({qs[l]})*({qs[m]})={v(i)} := by
  simp [valQ,valWide,hor3,hor10,values,{labs},minor{u}_{i},IntegerPolyRootReplay.eval]
  ring

'''
    write(prefix+f'Minors{u}',[hname],d,needed)
    d=f'''variable {{K : Type*}} [Field K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem spacing_product{u} (g y : K) :
    ({v(0)})^2-({v(1)})*({v(2)})=112*valWide g y critical{u} := by
  simp [valWide,hor10,values,minor{u}_0,minor{u}_1,minor{u}_2,critical{u},IntegerPolyRootReplay.eval]
  ring

theorem spacing_critical{u} [CharZero K] (g y d : K) (p : MomentPair {shape} d g (g*y)) :
    valWide g y critical{u}=0 := by
  have z:=((actual_moment{u}0 g y d).symm).trans p.zero
  have o:=((actual_moment{u}1 g y d).symm).trans p.one
  have q:=vanished_spacing _ _ _ _ _ _ d z o
  unfold spacingRes at q
  rw [spacing_minor{u}0,spacing_minor{u}1,spacing_minor{u}2,spacing_product{u}] at q
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)
'''
    write(prefix+f'Product{u}',[prefix+f'Minors{u}',prefix+f'Moment{u}0',prefix+f'Moment{u}1'],d,needed)
    # Core integer multipliers. Keep the large univariate xgcd payload out of row elaborations.
    d=seq('shiftU'+str(u),C['U'])+'\n'+seq('shiftV'+str(u),C['V'])+f"\ndef nodalTarget{u} : ZP := {pp(C['target'])}\n"
    Ucap,mcap,Vcap,Rcap=map(max,bound([C['U'],C['m'],C['V'],C['r']]))
    rowExp=(12*(Ucap*mcap+Vcap*Rcap)+bs(C['target'])).bit_length()+1
    write(prefix+f'Cofactors{u}',[hname],d)
    d=f'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 1800000 in\ntheorem original_rows{u} (i : Fin 12) :\n    equalCheck {1<<rowExp} (mixedExpr m{u} shiftU{u} critical{u} shiftV{u} zeroSeq zeroSeq i)\n      (.atom (rowTarget nodalTarget{u} i))=true := by\n  fin_cases i <;> decide\n'
    write(prefix+f'Rows{u}',[prefix+f'Cofactors{u}'],d,['FinCases'])
    vp,vq,k=C['bezout'];exp=(bs(vp)*bs(C['target'])+bs(vq)*bs(C['f3'])*bs(C['f12'])+k).bit_length()+1
    d=f'def euclidL{u} : ZP := {pp(vp)}\ndef euclidR{u} : ZP := {pp(vq)}\ndef constant{u} : ℤ := {k}\n'
    write(prefix+f'Univariate{u}',[prefix+f'Cofactors{u}'],d)
    d=f'''def bezLeft{u} : Expr := .plus (.times (.atom euclidL{u}) (.atom nodalTarget{u}))
  (.times (.atom euclidR{u}) (.times (.atom pencilThree{u}) (.atom pencilTwelve{u})))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem original_integer{u} :
    equalCheck {1<<exp} bezLeft{u} (.atom [constant{u}])=true := by decide

theorem target_escape{u} {{K : Type*}} [Field K] [CharZero K] (g : K)
    (z : IntegerPolyRootReplay.eval nodalTarget{u} g=0)
    (phase : IntegerPolyRootReplay.eval pencilThree{u} g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve{u} g=0) : False := by
  have p:=eq_of_packed g original_integer{u}
  change IntegerPolyRootReplay.eval euclidL{u} g*IntegerPolyRootReplay.eval nodalTarget{u} g+
    IntegerPolyRootReplay.eval euclidR{u} g*(IntegerPolyRootReplay.eval pencilThree{u} g*IntegerPolyRootReplay.eval pencilTwelve{u} g)=_ at p
  rw [z,mul_zero,mul_eq_zero.mpr phase,mul_zero,zero_add] at p
  change (0:K)=(constant{u}:K)+g*0 at p
  norm_num [constant{u}] at p
'''
    write(prefix+f'Integer{u}',[prefix+f'Univariate{u}'],d,['NormNum'])
    d=f'''variable {{K : Type*}} [Field K] [CharZero K]

theorem impossible_phase{u} (g y d : K) (ng : g≠0) (m : rawM g (g*{u}) (g*y)=0)
    (phase : IntegerPolyRootReplay.eval pencilThree{u} g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve{u} g=0)
    (pair : MomentPair {shape} d g (g*y)) : False := by
  have paid:=mass{u} g y
  rw [m,mul_zero] at paid
  have hm:=(mul_eq_zero.mp paid.symm).resolve_left (pow_ne_zero 6 ng)
  have rh:=spacing_critical{u} g y d pair
  change hor10 y (values g critical{u})=0 at rh
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,IntegerPolyRootReplay.eval]
  have q:=original_sum g y m{u} shiftU{u} critical{u} shiftV{u} zeroSeq zeroSeq nodalTarget{u}
    (fun i=>eq_of_packed g (original_rows{u} i))
  rw [hm,rh,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at q
  exact target_escape{u} g q.symm phase
'''
    write(prefix+f'Exit{u}',[prefix+f'Integer{u}',prefix+f'Rows{u}',prefix+f'Product{u}'],d)
    print('phase',u,': three original spacing minors, 2 moments, complete 12 padded rows. Packed bound bits',rowExp,exp)
print('Compared' if not a.out else 'Wrote',len(names),'native sources to the original-certificate plan.')
