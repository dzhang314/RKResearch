"""Generate the two original lost-shift scalar tables and unlocalized Q[g,Y] Bezout multipliers."""
import argparse,json,re,sys
from itertools import permutations
from pathlib import Path
from flint import fmpq_mpoly_ctx as QC,fmpz_poly as Z
r=Path(__file__).resolve().parent
d=json.loads((r.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())
ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args(); out=a.out or r.parents[1]/'lean/RKCert/ReviewedNative'
C=QC.get(('g','y'));g,y=C.gens();one=C.constant(1);G=Z([0,1]);zero=Z([])
def model(w,n):
    if not w:return one/n
    h,z=w[0];q=model(w[1:],n+1)
    return (q/n if h else q)-z*model(w[1:],n)
def det(t):
    if len(t)==1:return t[0][0]
    return sum((-1)**i*p*det([z[:i]+z[i+1:]for z in t[1:]])for i,p in enumerate(t[0]))
def coefficients(p):
    tab=p.to_dict(); assert all(v.denominator==1 for v in tab.values())and p.degrees()[1]<=3
    return [Z([int(tab.get((i,j),0))for i in range(p.degrees()[0]+1)])for j in range(4)]
def known(u,k):
    table=d['forms'][k][0]
    return [Z([sum(a*u**t for(z,t,v),a in table if z==i and v==j)for i in range(10)])for j in range(4)]
mod='RKCert.ReviewedNative.'
def write(name,imports,body):
    s='module\n\n'+''.join('public import '+mod+n+'\n'for n in imports)+'import Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.Ring\n\n@[expose] public section\nnamespace RKResearch.Certified.Graded.OrientedPencil\nopen GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror DepthEight.LostHead DepthEight.ShortFace\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n\n'+body.strip()+'\n\nend RKResearch.Certified.Graded.OrientedPencil\n'
    path=out/(name+'.lean')
    if a.out:out.mkdir(exist_ok=True,parents=True);path.write_text(s)
    else:assert path.read_text()==s,path
def pp(p):return '['+','.join(str(int(t))for t in p)+']'
def series(n,rows):return 'def '+n+' : Seq\n'+''.join(f'  | {i}=>{pp(v)}\n'for i,v in enumerate(rows)if v)+'  | _=>[]\n\n'
def restricted(u):
    prefix='SDIRK8ShortPencil'
    n=3-u;t=(True,g);e=(False,g+g*y);f=(False,g+2*g*y);zeroMark=(False,C.constant(0))
    tails=[[t],[t,t],[t,zeroMark]]; signatures=[[t,t,t],[t,e,t],[t,e,f]]
    R=[[40320*((-1)**sum(not z for z,_ in w))*model(q+[(z,v if z else 1-v)for z,v in reversed(w)],n)for q in tails]for w in signatures]
    T=[[coefficients(v)for v in q]for q in R]
    l=coefficients(det(R));m=[-4*v for v in known(u,0)]
    assert l==[896*G**2*v if u==1 else 14*(v//G)for v in known(u,2)]
    A=[[(m if j<3 else l)[i-j%3]if 0<=i-j%3<=3 else zero for j in range(6)]for i in range(6)]
    cof=[(-1)**j*det([row[:j]+row[j+1:]for row in A[1:]])for j in range(6)]
    common=zero
    for p in cof:common=common.gcd(p)
    U=[p//common for p in cof]
    target=sum((p*q for p,q in zip(A[0],U)),zero)
    assert all(not sum((p*q for p,q in zip(row,U)),zero)for row in A[1:])
    k,fac=target.factor();v3=next(q for q,e in fac if q.degree()==3);v12=next(q for q,e in fac if q.degree()==12)
    assert target==k*G**7*v3*v12
    print('shift',u,'Bézout:',[p.degree()for p in U],'; integer target',int(k),'g^7 times degrees 3 and 12; six original coefficient rows exact.')
    dname=f'{prefix}Data{u}'
    D=f'def pencilBank{u} : ℕ→ℕ→Seq\n'
    for i,row in enumerate(T):
        for j,pos in enumerate(row):
            for t,p in enumerate(pos):
                if p:D+=f'  | {i},{j},{t}=>{pp(p)}\n'
    D+='  | _,_,_=>[]\n\n'
    D+=series(f'pencilL{u}',l)+series(f'pencilU{u}',U[:3])+series(f'pencilV{u}',U[3:])
    for name,p in [('Target',target),('Three',v3),('Twelve',v12)]:
        D+=f'def pencil{name}{u} : ZP := {pp(p)}\n\n'
    write(dname,['SDIRK8ShortPencilMonomial',f'SDIRK8ShortFacePair{u}S'],D)
    for i in range(3):
        B='variable {K : Type*} [Field K] [CharZero K]\n\n'
        hop='Letter.hop g';ce='Letter.mark (1-(g+g*y))';cf='Letter.mark (1-(g+2*(g*y)))'
        rev=([hop,hop,hop],[hop,ce,hop],[cf,ce,hop])[i];sg=('1','(-1)','(-(-1))')[i]
        for j in range(3):
            letters='['+','.join(([hop],[hop,hop],[hop,'Letter.mark 0'])[j]+rev)+']'
            B+=f'''set_option maxHeartbeats 1400000 in
theorem slot{u}{i}{j} (g y : K) :
    scaledEntry g y {n} {i} {j}=hor4 y (values g (pencilBank{u} {i} {j})) := by
  change 40320*({sg}*model {letters} {n})=_
  norm_num [model,hor4,values,pencilBank{u},IntegerPolyRootReplay.eval]
  ring

'''
        write(f'{prefix}Words{u}{i}',[dname],B)
    B=f'''variable {{K : Type*}} [Field K] [CharZero K]

theorem physical_grid{u} (g y : K) (i j : Fin 3) :
    scaledEntry g y {n} i j=hor4 y (values g (pencilBank{u} i j)) := by
  fin_cases i <;> fin_cases j
'''+''.join(f'  · exact slot{u}{i}{j} g y\n'for i in range(3)for j in range(3))
    B+=f'''
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem read_det{u} (g y : K) :
    Profile.pencil3 (scaledEntry g y {n})=hor4 y (values g pencilL{u}) := by
  simp only [Profile.pencil3,{','.join(f'slot{u}{i}{j}'for i in range(3)for j in range(3))},hor4,values,pencilBank{u},pencilL{u},IntegerPolyRootReplay.eval]
  push_cast
  ring
'''
    write(f'{prefix}Det{u}',[f'{prefix}Words{u}{i}'for i in range(3)],B)
    B=f'''set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem all_cofactor_rows{u} (i : Fin 12) :
    equalCheck (2^220) (mixedExpr m{u} pencilU{u} pencilL{u} pencilV{u} zeroSeq zeroSeq i)
      (.atom (rowTarget pencilTarget{u} i))=true := by
  fin_cases i <;> decide

variable {{K : Type*}} [Field K] [CharZero K]

omit [CharZero K] in
theorem target_factor{u} (g : K) :
    IntegerPolyRootReplay.eval pencilTarget{u} g=
      {int(k)}*g^7*IntegerPolyRootReplay.eval pencilThree{u} g*IntegerPolyRootReplay.eval pencilTwelve{u} g := by
  simp only [pencilTarget{u},pencilThree{u},pencilTwelve{u},IntegerPolyRootReplay.eval]
  push_cast
  ring

theorem original_four{u} (g y : K) (ng : g≠0)
    (m : rawM g (g*{u}) (g*y)=0) (l : shortL g (g*{u}) (g*y)=0) :
    IntegerPolyRootReplay.eval pencilThree{u} g=0 ∨ IntegerPolyRootReplay.eval pencilTwelve{u} g=0 := by
  have mass:=mass{u} g y
  rw [m,mul_zero] at mass
  have hm:=(mul_eq_zero.mp mass.symm).resolve_left (pow_ne_zero 6 ng)
  have hl:=(read_det{u} g y).symm.trans (gate_{'one'if u==1 else 'two'} g y ng l)
  have pad : hor10 y (values g pencilL{u})=hor4 y (values g pencilL{u}):=by
    simp [hor10,hor4,values,pencilL{u},IntegerPolyRootReplay.eval]
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,IntegerPolyRootReplay.eval]
  have eq:=original_sum g y m{u} pencilU{u} pencilL{u} pencilV{u} zeroSeq zeroSeq pencilTarget{u}
    (fun i=>eq_of_packed g (all_cofactor_rows{u} i))
  rw [hm,pad,hl,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero,target_factor{u}] at eq
  have c : ({int(k)}:K)*g^7≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 7 ng)
  simpa only [mul_eq_zero,c,false_or] using eq.symm
'''
    write(f'{prefix}Factor{u}',[f'{prefix}Det{u}'],B)
for u in [1,2]:restricted(u)
