"""Generate all bounded proof pages for the exact unlocalized Bezout combination."""
import argparse
from collections import Counter
from pathlib import Path
from arithmetic import work,tree,tall,coeff
ap=argparse.ArgumentParser();ap.add_argument('--emit',type=Path);ap.add_argument('--check',type=Path);args=ap.parse_args()
D=work();src={};ns='RKResearch.Certified.Graded.DepthEight.LostHead'
def wrap(name,imports,body,extra=()):
    hdr=''.join('public import RKCert.ReviewedNative.'+x+'\n' for x in imports)+''.join('import '+x+'\n' for x in extra)
    src[name]='module\n\n'+hdr+'\n@[expose] public section\nnamespace '+ns+'\n'+body.strip()+'\n\nend '+ns+'\n'
def hor(k,fn,x='x'):
    s=fn(k-1)
    for i in reversed(range(k-1)):s=fn(i)+'+'+x+'*('+s+')'
    return s
def lit(p):return '['+','.join(str(int(a)) for a in p)+']'
def univ(p):return hor(len(p),lambda i:str(int(p[i])),'g') if len(p) else '0'
def bi(p):return hor(len(p),lambda i:'('+univ(p[i])+')')
def calls(*names):return ' '.join('('+x+')' if ' ' in x else x for x in names)
digits='0123456789AB';pre='SDIRK8Lost'
isum=lambda ops,zero,ap: (zero if not ops else ops[0] if len(ops)==1 else ap(ops[0],isum(ops[1:],zero,ap)))
def plus(a,b):return f'(op {a} {b})'
def mp(a,b):return f'(mp {a} {b})'
def pairs(i,p,n,q,m):return [(p,j,q,i-j) for j in range(n) if 0<=i-j<m]
def pieces(i):return pairs(i,'l',4,'u',9)+pairs(i,'p',10,'v',3)
def en(i):return isum([mp('('+p+' '+str(j)+')','('+q+' '+str(k)+')') for p,j,q,k in pieces(i)],'nil',plus)
def aux(i):return f'rowWith op mp nil l u p v {i}'
row='def rowWith {R : Type*} (op mp : R→R→R) (nil : R) (l u p v : ℕ→R) : ℕ→R\n'+''.join(f'  | {i} => {en(i)}\n' for i in range(12))+'  | _ => nil'
common='open IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n';vs='variable {K : Type*} [Field K] [CharZero K]\n'
public='public import RKCert.ReviewedNative.'
gen=row+'\n\n'+'''def rowValue {K : Type*} [CommRing K] (l u p v : ℕ→K) := rowWith (·+·) (·*·) 0 l u p v

def wordRow (l u p v : ℕ→ZP) := rowWith Expr.plus Expr.times (.atom [])
  (fun j=>.atom (l j)) (fun j=>.atom (u j)) (fun j=>.atom (p j)) (fun j=>.atom (v j))

def values {K : Type*} [CommRing K] (g : K) (l : ℕ→ZP) : ℕ→K := fun i=>eval (l i) g

'''
for i in range(12):gen+=f'''
theorem rowSpec{digits[i]} {{K : Type*}} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v {i})=rowValue (values g l) (values g u) (values g p) (values g v) {i} := rfl
'''
for k in [3,4,9,10,12]:gen+=f'def hor{k} {{K : Type*}} [CommRing K] (x : K) (p : ℕ→K) := '+hor(k,lambda j:'p '+str(j))+'\n'
lines='\n'.join(f'    (h{i} : rowValue l u p v {i}='+('result' if i==0 else '0')+')' for i in range(12))
def rn(k,p):return hor(k,lambda j:p+' '+str(j))
def val(i):return isum(['('+a+' '+str(j)+')*('+b+' '+str(k)+')' for a,j,b,k in pieces(i)],'0',lambda a,b:'('+a+'+'+b+')')
gen+=f'''
set_option maxHeartbeats 2000000 in
theorem collect_rows {{K : Type*}} [CommRing K] (x : K) (l u p v : ℕ→K) (result : K)
{lines} :
    hor4 x l*hor9 x u+hor10 x p*hor3 x v=result := by
  have all : hor4 x l*hor9 x u+hor10 x p*hor3 x v=hor12 x (rowValue l u p v):=by
    change ({rn(4,'l')})*({rn(9,'u')})+({rn(10,'p')})*({rn(3,'v')})={hor(12,val)}
    ring
  rw [all,hor12,'''+','.join('h'+str(i) for i in range(12))+']\n  simp'
wrap(pre+'CombinationRows',['IntegerPackedExprEquality'],common+gen,['Mathlib.Tactic.FinCases','Mathlib.Tactic.Ring'])
def array(name,xs):return 'def '+name+' : ℕ→ZP\n'+''.join('  | '+str(i)+' => '+lit(p)+'\n' for i,p in enumerate(xs))+'  | _ => []\n'
data=common+''.join(array(p,D[p])+'\n' for p in ['L','S','R'])
wrap(pre+'OriginalPolys',[pre+'CombinationRows'],data)
for a,p in [('s','S'),('r','R')]:
    n=pre+p+'Witness'
    ds=D[a]
    data=common+array('u'+p,ds['u'])+'\n'+array('v'+p,ds['v'])+'\ndef res'+p+' : ZP := '+lit(ds['result'])
    wrap(n,[pre+'OriginalPolys'],data)
    for off in [0,4,8]:
        b=common+'variable {K : Type*} [CommRing K]\n'
        for i in range(off,off+4):
            pp='res'+p if i==0 else '[]'
            co=ds['result'] if i==0 else []
            dic={'l':D['L'],'u':ds['u'],'p':D[p],'v':ds['v']}
            norm=lambda P:sum(abs(int(z)) for z in P)
            bound=sum(norm(dic[ppp][j])*norm(dic[qq][k]) for ppp,j,qq,k in pieces(i))+norm(co)
            ex=bound.bit_length()
            b+=f'''
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem {a}Packed{digits[i]} : equalCheck (2^{ex}) (wordRow L u{p} {p} v{p} {i}) (.atom {pp})=true := by decide

theorem {a}Row{digits[i]} (g : K) : rowValue (values g L) (values g u{p}) (values g {p}) (values g v{p}) {i}='''+('eval res'+p+' g' if i==0 else '0')+f''' :=
  (rowSpec{digits[i]} g L u{p} {p} v{p}).symm.trans (eq_of_packed g {a}Packed{digits[i]})
'''
        wrap(pre+p+'Row'+str(off//4),[n],b)
    b=common+'variable {K : Type*} [CommRing K]\n'+f'''
theorem result{p}_zero (g x : K) (l : hor4 x (values g L)=0) (p : hor10 x (values g {p})=0) :
    eval res{p} g=0 := by
  have z:=collect_rows x (values g L) (values g u{p}) (values g {p}) (values g v{p}) (eval res{p} g)
    '''+' '.join(f'({a}Row{digits[i]} g)' for i in range(12))+'''
  simpa [l,p] using z.symm
'''
    wrap(pre+p+'OriginalResult',[pre+p+'Row'+str(o) for o in range(3)],b,['Mathlib.Tactic.FinCases'])
m=D['M'];sa=D['Sa'];ra=D['Ra'];goal=D['GT']
norm=lambda P:sum(abs(int(z)) for z in P)
b=(norm(sa)*norm(D['s']['result'])+norm(ra)*norm(D['r']['result'])+m).bit_length()
lo=common+vs+'\ndef lastS : ZP := '+lit(sa)+'\ndef lastR : ZP := '+lit(ra)+'\ndef finalTarget : ZP := '+lit(goal)+f'''

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem final_packed : equalCheck {1<<b}
    (.plus (.times (.atom lastS) (.atom resS)) (.times (.atom lastR) (.atom resR))) (.atom finalTarget)=true := by decide

theorem scalar_impossible (g x : K) (ng : g≠0)
    (l : hor4 x (values g L)=0) (s : hor10 x (values g S)=0) (r : hor10 x (values g R)=0) : False := by
  have c:=eq_of_packed g final_packed
  change eval lastS g*eval resS g+eval lastR g*eval resR g=eval finalTarget g at c
  rw [resultS_zero g x l s,resultR_zero g x l r,mul_zero,mul_zero,add_zero] at c
  have target : eval finalTarget g=({m}:K)*g^12:=by
    dsimp only [finalTarget,eval]
    push_cast
    ring
  rw [target] at c
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 12 ng)) c.symm
'''
wrap(pre+'ScalarImpossible',[pre+'SOriginalResult',pre+'ROriginalResult'],lo,['Mathlib.Tactic.Ring','Mathlib.Tactic.NormNum'])
ar=tall()
for i,z in enumerate(ar,1):
    t='abcde'[i-1];let='.hop g';w='['+','.join([let]*i)+']';body='open ShiftedWords Accelerated CubicReads\n'+vs+f'''
def W{i} (g x : K) : K := {bi(coeff(z))}

set_option maxHeartbeats 2400000 in
theorem tall{i} (g x : K) :
    80640*(origins g (seed g (g*x) [])).{t}=g^3*W{i} g x := by
  change 80640*scan {w} (seed g (g*x) []) 0=_
  rw [←read_scan]
  norm_num [oneRead,frontMark,twiceHop,model,slope,feedCoefficient,W{i}]
  ring
'''
    wrap(pre+'Head'+str(i),['SDIRK8OneEndedLossConditions'],body,['Mathlib.Tactic.Ring','Mathlib.Tactic.NormNum'])
from arithmetic import g as gg
a0,b0,c0,d0,e0=ar
for i,(raw,expr,need) in enumerate([
    (-c0*d0*d0+2*gg*c0**2*d0,'-(W3 g x)*(W4 g x)^2+2*g*(W3 g x)^2*W4 g x',[3,4]),
    (2*gg**2*c0**3-3*gg**2*b0*c0*d0,'2*g^2*(W3 g x)^3-3*g^2*W2 g x*W3 g x*W4 g x',[2,3,4]),
    (-4*gg*b0*d0*d0,'-4*g*W2 g x*(W4 g x)^2',[2,4])]):
    nn=pre+'RPartial'+str(i)
    body='variable {K : Type*} [Field K]\n'+f'''
def fracR{i} (g x : K) : K := {bi(coeff(raw))}

set_option maxHeartbeats 4000000 in
theorem partR{i} (g x : K) : {expr}=fracR{i} g x := by
  norm_num [fracR{i},'''+','.join('W'+str(k) for k in need)+''']
  ring
'''
    wrap(nn,[pre+'Head'+str(k) for k in need],body,['Mathlib.Tactic.Ring','Mathlib.Tactic.NormNum'])
src[pre+'ScalarImpossible']=src[pre+'ScalarImpossible'].replace('module\n\n','module\n\npublic import Mathlib.Algebra.Field.Basic\npublic import Mathlib.Algebra.CharZero.Defs\n',1)
if args.emit:args.emit.mkdir(parents=True,exist_ok=True)
for n,s in src.items():
    if args.emit:(args.emit/(n+'.lean')).write_text(s)
    if args.check:assert (args.check/(n+'.lean')).read_text()==s,n
print('generated',len(src),'native sources; two complete integer bivariate combinations, final integer identity, and five physical tall calibrations')
