"""Emit exact weighted contexts, six polynomial read modes, and all ordinary source gates."""
from functools import cache
from itertools import product
# Loads only the literal trace; the parent module also writes its deterministic attachment shards.
from make_attachment import *
# Store common contents once to avoid repeated huge literal coefficients.
from math import gcd
import make_attachment as _arith
_origpoly=_arith.lp
def _compact_poly(p):
    vals=[int(x)for x in p.coeffs()]
    g=gcd(*vals)
    if g>10**18 and len(vals)>1:
        return '(ERK12Native.smul '+str(g)+' '+_origpoly(p/g)+')'
    return _origpoly(p)
_arith.lp=_compact_poly

words=[''.join(w) for n in range(6) for w in product('XL',repeat=n)]
wk={w:i for i,w in enumerate(words)}
word=lambda w:'['+','.join('true' if a=='L' else 'false' for a in w)+']'
core=A
Tmat=[[core[9+i][9+j] if j<i else zero for j in range(20)]for i in range(20)]
W0=b[9:]; ct=[clks[a]for a in clkRaw]
csp=[[(i,Tmat[i][j]) for i in range(20)if Tmat[i][j]!=zero]for j in range(20)]
@cache
def qvec(w):
 if not w:return W0
 vs=qvec(w[1:])
 if w[0]=='X':return [fmul(c,v)for c,v in zip(ct,vs)]
 return [fsum(fmul(x,vs[i])for i,x in sp)for sp in csp]
def qleaf(w,i):
 if not w:return rt(W0[i],rbDen)
 return rt(qvec(w)[i])
def qfmt(w,i):
 k=len(w)-len(w.lstrip('X')); r=w[k:]
 return qleaf(r,i) if k==0 else rt(cp[clkRaw[i]][k]).mul(qleaf(r,i))
def common_args(w,i):
 return [rt(Tmat[j][i],rawDen[9+j]).mul(qfmt(w,j)) for j,_ in csp[i]]
def ctr(imp,s):return module(imp,'open ERK12Native.SourceBudget\n'+s)
bold=lambda n:n*' '
for sz in range(6):
 s=''
 for u in (w for w in words if len(w)==sz):
  i=wk[u]; nm=f'memo{i:02}'
  vals=qvec('L'+u)
  s+=f'def {nm} : Nat → Reading\n'+''.join(f'  | {j} => {reading(p)}\n'for j,p in enumerate(vals))+'  | _ => zeroRead\n'
  s+=f'theorem {nm}_pos : (List.range 20).all (fun j=>decide (0 < ({nm} j).den))=true := by decide +kernel\n'
 (OUT/f'Memo{sz:02}.lean').write_text(ctr(['ContextCore'],s))
s='def leadingMemo : Word→Nat→Reading\n'+''.join(f'  | {word(w)}, i => memo{j:02} i\n'for w,j in wk.items())+'  | _,_ => zeroRead\n'
s+='def memo : Tape\n  | [],i => tailWeight i\n  | true::w,i => leadingMemo w i\n  | false::_,_ => zeroRead\n'
s+='theorem memoPositive : ∀ w : Word, w.length≤5 → (List.range 20).all (fun i=>decide (0 < (leadingMemo w i).den))=true\n'
s+=''.join(f'  | {word(w)},_ => memo{j:02}_pos\n'for w,j in wk.items())
s+='  | _::_::_::_::_::_::_,h => by simp at h\n'
s+='def supports : ColSupport\n'+''.join(f'  | {j} => {ls(i for i,_ in sp)}\n'for j,sp in enumerate(csp))+'  | _ => []\n'
s+='theorem supportsCheck : (List.range 20).all (fun j=>colChecked j (supports j))=true := by decide +kernel\n'
(OUT/'MemoData.lean').write_text(ctr([f'Memo{i:02}'for i in range(6)],s))
h0=[0,1,-3,2];h1=[0,1,-7,18,-20,8];Kmid=[0,4,-4]
modes=[h0,h1,[0]+h0,[0,0]+h0,[0,0,0]+h0,Kmid]
polfmt={}; fpairs={}
for i in range(11):
 s=''; reads=[]; receipts=[]
 for k,v in enumerate(modes):
  for primitive in (False,True):
   fs=[(int(v[j]) if j<len(v) else 0) for j in range(7)]
   pl='true' if primitive else 'false'
   aa=[rt(cp[i][j+int(primitive)]).scale(co,(j+1) if primitive else 1)for j,co in enumerate(fs)]
   ex=fsum(fscale(cp[i][j+int(primitive)],Q(co,(j+1) if primitive else 1))for j,co in enumerate(fs))
   polfmt[k,i,primitive]=rt(ex)
   fpairs[k,i,primitive]=ex
   reads.append(f'  | {k},{pl} => {reading(ex)}\n')
   receipts.append(f'  | {k},{pl} => '+sh_recipe(aa,rt(ex))+'\n')
 s+=f'def form{i:02} : Nat→Bool→Reading\n'+''.join(reads)+'  | _,_ => zeroRead\n'
 s+=f'def formCert{i:02} : Nat→Bool→Recipe\n'+''.join(receipts)+'  | _,_ => recipeDefault\n'
 s+=f'''theorem form{i:02}_checks : (List.range 6).all (fun k=>[false,true].all
   (fun f=>checkRec (modeTerms k {i} f) (form{i:02} k f) (formCert{i:02} k f)))=true := by decide +kernel
'''
 (OUT/f'Form{i:02}.lean').write_text(ctr(['ContextCore'],s))
body='def forms : Forms\n'+''.join(f'  | m,{i},f => form{i:02} m f\n'for i in range(11))+'  | _,_,_ => zeroRead\n'
body+='def formsCert : Nat→Nat→Bool→Recipe\n'+''.join(f'  | m,{i},f => formCert{i:02} m f\n'for i in range(11))+'  | _,_,_ => recipeDefault\n'
src='  have H : '+' ∨ '.join(f'i={j}'for j in range(11))+' := by omega\n'+'  rcases H with '+'|'.join('rfl'for _ in range(11))+'\n'
body+='''theorem forms_checked (i : Nat) (hi : i<11) :
  (List.range 6).all (fun k=>[false,true].all
    (fun f=>checkRec (modeTerms k i f) (forms k i f) (formsCert k i f)))=true := by
'''+src+''.join(f'  · exact form{i:02}_checks\n'for i in range(11))
(OUT/'FormsData.lean').write_text(ctr([f'Form{i:02}'for i in range(11)],body))
def shrt(w,j):
 aa=[qleaf('L'+w,i).mul(rt(cp[clkRaw[i]][j])) for i in range(20)]
 aa.extend(qfmt(w,i).mul(rt(cp[clkRaw[i]][j+1])).scale(-1,j+1)for i in range(20))
 return aa
def mode(w,k):
 aa=[qleaf('L'+w,i).mul(polfmt[k,clkRaw[i],False])for i in range(20)]
 aa.extend(qfmt(w,i).mul(polfmt[k,clkRaw[i],True]).scale(-1,1)for i in range(20))
 return aa
def pair(w,k):return mode('L'+w,k)+[f.scale(1,[32,96][k])for f in mode(w,5)]
def recipes(ts):return '['+','.join(sh_recipe(x,rt(zero))for x in ts)+']'
def packwrite(words):
 for j,w in enumerate(words):
  rs=['['+','.join(sh_recipe(common_args(w,i),qleaf('L'+w,i))for i in range(20))+']']
  short=recipes([shrt(w,k)for k in range(11-len(w))]) if len(w)<=3 else '[]'
  six=recipes([mode(w,k)for k in range(2)]) if len(w)<=4 or w.startswith('X') else '[]'
  seven=recipes([mode(w,k)for k in (0,2,3,4)]) if len(w)<=4 else '[]'
  paired=recipes([pair(w,k)for k in range(2)]) if len(w)==4 else '[]'
  rr=f'def wordRec{j:02} : List Recipe := {rs[0]}\n'
  rr+=f'def wordPay{j:02} : Payments := ⟨{short},{six},{seven},{paired}⟩\n'
  rr+=f'theorem wordRec{j:02}_ok : weightedStep memo supports {word(w)} wordRec{j:02}=true := by decide +kernel\n'
  rr+=f'theorem wordPay{j:02}_ok : checkPay memo forms {word(w)} wordPay{j:02}=true := by decide +kernel\n'
  (OUT/f'Word{j:02}.lean').write_text(ctr(['MemoData','FormsData'],rr))
packwrite(words)
s='def ctxRec : Word→List Recipe\n'+''.join(f'  | {word(w)} => wordRec{j:02}\n'for j,w in enumerate(words))+'  | _ => []\n'
s+='def ctxPay : Word→Payments\n'+''.join(f'  | {word(w)} => wordPay{j:02}\n'for j,w in enumerate(words))+'  | _ => ⟨[],[],[],[]⟩\n'
for n,fn,ty in [('ctxRec','weightedStep memo supports w (ctxRec w)','wordRec'),('ctxPay','checkPay memo forms w (ctxPay w)','wordPay')]:
 s+=f'theorem {n}_ok : ∀ w : Word, w.length≤5 → {fn}=true\n'
 s+=''.join(f'  | {word(w)},_ => {ty}{j:02}_ok\n'for j,w in enumerate(words))
 s+='  | _::_::_::_::_::_::_,h => by simp at h\n'
(OUT/'ContextData.lean').write_text(ctr([f'Word{j:02}'for j in range(len(words))],s))
s='def scalarCert : Nat→Recipe\n'
for j in range(12):
 r=rt((P([Q(1,j+1)]),Z))
 s+=f'  | {j} => '+sh_recipe([rt(W0[i],rbDen).mul(rt(cp[clkRaw[i]][j]))for i in range(20)],r)+'\n'
s+='  | _ => recipeDefault\n'
s+= '''theorem scalar_checked : (List.range 12).all
  (fun k=>checkRec (scalarTerms k) (scalarWant k) (scalarCert k))=true := by decide +kernel
'''
(OUT/'RawScalarData.lean').write_text(ctr(['ContextCore'],s))
print('all 63 exact weighted contexts and their direct short, mode, and coupled payments emitted',flush=True)
