"""Generate the native signed seven-site exit from the complete original integer witnesses."""
from pathlib import Path
import argparse,hashlib,json,lzma,sys
r=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args()
w=lzma.decompress((r.parent/'sdirk-eight-nine-chain-signed-undetected-seven-nodal/witness.json.xz').read_bytes())
assert hashlib.sha256(w).hexdigest()=='33c60867a27e8f6f519c476ec84f35543936a00ab8b7e57c98e052ad95b5bf30'
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
out=a.out or r.parents[1]/'lean/RKCert/ReviewedNative'
names=[]
def write(name,imp,body,tools=()):
    name='SDIRK8SignedSeven'+name
    text='module\n\n'+''.join('public import RKCert.ReviewedNative.'+n+'\n' for n in imp)+''.join('import Mathlib.Tactic.'+n+'\n'for n in tools)
    text+='\n@[expose] public section\nnamespace RKResearch.Certified.Graded.DepthNine.SignedNodal\nopen ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n\n'+body.strip()+'\n\nend RKResearch.Certified.Graded.DepthNine.SignedNodal\n'
    nm=out/(name+'.lean')
    if a.out:out.mkdir(parents=True,exist_ok=True);nm.write_text(text)
    else:assert nm.read_text()==text,nm
    names.append(name);return name
def pp(q):return '['+','.join(map(str,q))+']'
def seq(n,v):return 'def '+n+' : Seq\n'+''.join(f'  | {j}=>{pp(p)}\n'for j,p in enumerate(v)if p)+'  | _=>[]\n'
def sparse(rows):return {(i,j):v for j,row in enumerate(rows)for i,v in enumerate(row)if v}
def plus(a,b):
    q=a.copy()
    for i,t in b.items():q[i]=q.get(i,0)+t
    return {k:v for k,v in q.items()if v}
def scale(v,a):return {k:t*v for k,t in a.items()if t*v}
def mul(a,b):
    q={}
    for (i,j),u in a.items():
        for (l,k),v in b.items():q[i+l,j+k]=q.get((i+l,j+k),0)+u*v
    return {k:v for k,v in q.items()if v}
def rows(p):return [[p.get((i,j),0)for i in range(1+max((l for l,k in p if k==j),default=-1))]for j in range(1+max(j for i,j in p))]
def cap(r):return max(sum(map(abs,v))for v in r)
def length(u):return sum(map(abs,u))
def zread(v):return f'seqRead g y {v}'
tools=['NormNum','Ring']
for C in json.loads(w):
    x=C['x'];stem=str(x);o='(2*g)'if x==1 else 'g';D=sparse(C['d']);S=sparse(C['s']);A={(1,0):3-x};AS=mul(A,D)
    blocks=[mul(S,plus(scale(2,S),scale(-1,AS))),mul(D,plus(scale(3,S),scale(-1,AS))),mul(D,D)]
    q=[f'base{x}{k}'for k in range(3)];v=[f'stamp{x}{k}' for k in range(3)]
    V=f'constraint{x}';data='\n'.join(seq(j,p)for j,p in zip(q,C['p']))+'\n'+'\n'.join(seq(j,rows(p)) for j,p in zip(v,blocks))+'\n'+seq(V,C['z'])
    inputf=write('Data'+stem,['SDIRK8NineSignedBlindFormula',f'SDIRK8ShortPencilData{x}'],data)
    const='variable {K : Type*} [Field K]\n\n'
    bas=const
    for k in range(3):
        bas+=f'''theorem original_base{x}{k} (g y : K) : baseRead g (g*{x}) (g*y) {k}={zread(q[k])} := by
  simp [baseRead,five,ScaledNodalQuadrature.read,ScaledNodalQuadrature.weight,seqRead,hor10,values,{q[k]},IntegerPolyRootReplay.eval]
  ring

'''
    basef=write('Base'+stem,[inputf],bas,tools)
    d=f'input p{x}S g y 0';s=f'input p{x}S g y 1'
    forms=[f'({s})*(2*({s})-{o}*({d}))',f'({d})*(3*({s})-{o}*({d}))',f'({d})^2']
    pr=[]
    for k in range(3):
        n=f'original_stamp{x}{k}';pr.append(write('Stamp'+stem+str(k),[inputf],const+f'''set_option maxHeartbeats 2800000 in
theorem {n} (g y : K) : {forms[k]}={zread(v[k])} := by
  simp [input,p{x}S,hor4,seqRead,hor10,values,{v[k]},IntegerPolyRootReplay.eval]
  ring''',tools))
    fstr=f'(1+2*y-y^2)*(({zread(v[2])})*({zread(q[2])})-({zread(v[1])})*({zread(q[1])})+({zread(v[0])})*({zread(q[0])}))'
    cert=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem original_constraint{x} (g y : K) : {fstr}={C['content']}*({zread(V)}) := by
  simp [seqRead,hor10,values,{','.join(v+q+[V])},IntegerPolyRootReplay.eval]
  ring

theorem scaled_constraint{x} (g y : K) : hom g (g*{x}) y {o} ({d}) ({s})=
    {C['content']}*({zread(V)}) := by
  unfold hom
  rw [{','.join(f'original_base{x}{k}'for k in range(3))},
    {','.join(f'original_stamp{x}{k}'for k in range(3))},original_constraint{x}]
'''
    cf=write('Constraint'+stem,[basef,*pr],const+cert,tools)
    uf=write('Cofactors'+stem,[inputf],seq('mult'+stem,C['U'])+'\n'+seq('lift'+stem,C['V'])+
             f"\ndef target{x} : ZP := {pp(C['target'])}")
    caprow=(12*(cap(C['m'])*cap(C['U'])+cap(C['z'])*cap(C['V']))+length(C['target'])).bit_length()+1
    rr=write('Rows'+stem,[uf],f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem bez_rows{x} (i : Fin 12) :
    equalCheck {1<<caprow} (mixedExpr m{x} mult{x} constraint{x} lift{x} zeroSeq zeroSeq i)
      (.atom (rowTarget target{x} i))=true := by
  fin_cases i <;> decide''',['FinCases'])
    pa,pb,scalar=C['bez']
    un=write('IntegerData'+stem,[uf],f'def left{x} : ZP := {pp(pa)}\ndef right{x} : ZP := {pp(pb)}\ndef scalar{x} : ℤ := {scalar}')
    capb=(length(pa)*length(C['target'])+length(pb)*length(C['f3'])*length(C['f12'])+scalar).bit_length()+1
    ex=write('Integer'+stem,[un],f'''def combine{x} : Expr := .plus (.times (.atom left{x}) (.atom target{x}))
  (.times (.atom right{x}) (.times (.atom pencilThree{x}) (.atom pencilTwelve{x})))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem bez_integer{x} : equalCheck {1<<capb} combine{x} (.atom [scalar{x}])=true := by decide

theorem target_impossible{x} {{K : Type*}} [Field K] [CharZero K] (g : K) (z : eval target{x} g=0)
    (f : eval pencilThree{x} g=0 ∨ eval pencilTwelve{x} g=0) : False := by
  have e:=eq_of_packed g bez_integer{x}
  change eval left{x} g*eval target{x} g+eval right{x} g*(eval pencilThree{x} g*eval pencilTwelve{x} g)=_ at e
  rw [z,mul_zero,mul_eq_zero.mpr f,mul_zero,zero_add] at e
  change (0:K)=(scalar{x}:K)+g*0 at e
  norm_num [scalar{x}] at e''',['NormNum'])
    exitf=write('Exit'+stem,[ex,rr,cf],f'''variable {{K : Type*}} [Field K] [CharZero K]

theorem impossible{x} (g y m : K) (ng : g≠0) (big : rawM g (g*{x}) (g*y)=0)
    (f : eval pencilThree{x} g=0 ∨ eval pencilTwelve{x} g=0)
    (middle : stamp1 g (g*{x}) (g*y)=m*rawD g (g*{x}) (g*y))
    (original : beta g (g*y)*read7 g (g*{x}) (g*y) {o} m=0) : False := by
  have prod0:=pair{x}S_0 g y
  have prod1:=pair{x}S_1 g y
  change 161280*stamp1 g (g*{x}) (g*y)=g^6*({s}) at prod1
  have mixed : g^6*(({s})-m*({d}))=0:=by
    linear_combination -prod1+m*prod0+161280*middle
  have mid:=sub_eq_zero.mp ((mul_eq_zero.mp mixed).resolve_left (pow_ne_zero _ ng))
  have H:=homogeneous_paid g (g*{x}) y {o} ({d}) ({s}) m ng mid original
  rw [scaled_constraint{x}] at H
  have hz:=(mul_eq_zero.mp H).resolve_left (by norm_num : ({C['content']}:K)≠0)
  change hor10 y (values g constraint{x})=0 at hz
  have mass:=mass{x} g y
  rw [big,mul_zero] at mass
  have hm:=(mul_eq_zero.mp mass.symm).resolve_left (pow_ne_zero 6 ng)
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,eval]
  have iden:=original_sum g y m{x} mult{x} constraint{x} lift{x} zeroSeq zeroSeq target{x}
    (fun i=>eq_of_packed g (bez_rows{x} i))
  rw [hm,hz,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at iden
  exact target_impossible{x} g iden.symm f''',['LinearCombination','NormNum'])
    print('phase',x,'tested both original placement rows, three stamp products and all 12 undivided cofactors; packing bits',caprow,capb)
print('Generated'if a.out else 'Compared',len(names),'native files, in the exact original-witness order.')
