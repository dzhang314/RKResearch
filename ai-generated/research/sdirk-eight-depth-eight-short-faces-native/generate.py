"""Emit bounded proof shards for the two original integral certificates; no approximate or modular stage."""
import argparse,hashlib,importlib.util,json,sys
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True);ap.add_argument('--check',action='store_true');args=ap.parse_args()
ROOT=Path(__file__).resolve().parents[1];old=ROOT/'sdirk-eight-depth-eight-short-head-direct-trilinears'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(old/'SHA256SUMS')=='342373559c6e0da8ea9d89beef442b98685504ca5d663cf673af20c14f6c3efa'
assert sha(old/'witness.json')=='ac7fca7477f105a33c8d832c0bbded0fe9c8d1a71ee7c2065e42cd65f8aa7245'
spec=importlib.util.spec_from_file_location('original',old/'certify.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
prefix='SDIRK8ShortFace';ns='RKResearch.Certified.Graded.DepthEight.ShortFace';files={}
def emit(n,imports,body,tactics=()):
 body='module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n'for i in imports)+''.join('import Mathlib.Tactic.'+i+'\n'for i in tactics)+'\n@[expose] public section\nnamespace '+ns+'\n'+body.strip()+'\n\nend '+ns+'\n'
 path=args.out/(n+'.lean');raw=body.encode()
 if args.check:assert path.read_bytes()==raw,n
 else:path.write_bytes(raw)
 files[n]=hashlib.sha256(raw).hexdigest()
def emitL(n,im,b,t=()):emit(prefix+n,[prefix+j for j in im],b,t)
def seq(name,rows):return 'def '+name+' : Seq\n'+''.join(f'  | {i}=>'+json.dumps(z,separators=(',',':'))+'\n'for i,z in enumerate(rows)if any(z))+'  | _=>[]\n'
def chart(name,ps):
 return 'def '+name+' : Chart\n'+''.join(f'  | {i},{j}=>'+json.dumps(z,separators=(',',':'))+'\n'for i,p in enumerate(ps)for j,z in enumerate(p)if any(z))+'  | _,_=>[]\n'
def pt(p,k):
 return [sum(k**j*r[i] for j,r in enumerate(p)if len(r)>i)for i in range(max(map(len,p)))]
def norm(x):return sum(map(abs,x))
def coeffs(p):return [[int(v)for v in q]for q in a.coeffs(p)]
def cases(n,f,spaces=4):return '\n'.join(' '*spaces+'· '+f(i)for i in range(n))+'\n'
def target(s):return 'target'+str(s)
O='open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing\n'
Op='open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead\n'
Old=json.loads((old/'witness.json').read_text())
for obj in Old:
 s=obj['short'];S=str(s);data='Data'+S
 m,hH,fF=(obj[j]for j in ['M','H','F'])
 sides={}
 for long in (False,True):
  u,v=(a.v,a.C.constant(s))if long else(a.C.constant(s),a.v)
  M,D,A,B,G=a.raw(5 if long else 3,u,v);first=0 if long else 1;rows=[D,A]
  for l,r in [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)]:
   w=[None]*5
   if r:w[2:4]=[(1-a.g*(1+2*v),1),(1-a.g*(1+v),1)]
   if l==1:w[first]=(0,1)
   if l==2:w.pop(first)
   rows.append(a.read(u,None,w))
  assert all(p.degrees()[1]<=3 for p in rows)
  D,A,p,q,z,y,j,k=rows;assert p*(D*y-A*k)-(D*z-A*j)*q==G
  assert coeffs(M)==m and coeffs(G)==(hH if long else fF)
  tag=S+('L'if long else'S')
  sides[tag]=list(map(coeffs,rows))
 b=O+'\n'+seq('m'+S,m)+'\n'+seq('f'+S,fF)+'\n'+seq('h'+S,hH)+'\n'
 for tag,ps in sides.items():b+=chart('p'+tag,ps)+'\n'
 emitL(data,['Interpolation','Combination'],b)
 for long in [False,True]:
  tag=S+('L'if long else'S');pname='p'+tag;L=str(long).lower();P=sides[tag]
  u,v=('v',S)if long else (S,'v');t='(g*'+u+')';u2='(g*'+v+')'
  b=Op+'variable {K : Type*} [Field K] [CharZero K]\n'
  if not long:
   b+=f'\ntheorem mass{S} (g v : K) : 161280*rawM g {t} {u2}=g^6*hor4 v (values g m{S}) := by\n'
   b+=f'  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,rawM,cellNNN]\n'
   b+=f'  simp only [value,panel,dataNNN,hor4,values,m{S},IntegerPolyRootReplay.eval]\n  push_cast\n  ring\n'
  for i,(word,raw)in enumerate([('NN',f'rawD g {t} {u2}'),('CNN'if long else'NCN',f'rawA {L} g {t} {u2}')]):
   b+=f'\ntheorem pair{tag}_{i} (g v : K) : 161280*{raw}=g^6*input {pname} g v {i} := by\n'
   letters=','.join('.hop g'if c=='N'else'.mark 0'for c in word)
   b+=f'  change 161280*trace g {t} {u2} [{letters}]=_\n  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,cell{word}]\n'
   b+=f'  simp only [value,panel,data{word},input,hor4,values,{pname},IntegerPolyRootReplay.eval]\n  push_cast\n  ring\n'
  emitL('Pair'+tag,[data],b,['Ring','NormNum'])
  for k in range(3):
   b=Op+'variable {K : Type*} [Field K] [CharZero K]\n'
   for i in range(2*k,2*k+2):
    b+=f'\nset_option maxHeartbeats 1800000 in\ntheorem word{tag}_{i} (g v : K) :\n    80640*front g {t} (readWord {L} g {u2} {i})=g^3*input {pname} g v {i+2} := by\n'
    b+=f'  rw [three_reads]\n  apply congrArg (fun z:K=>g^3*z)\n  norm_num [readWord,flagWord,shorter,markCode,model,profile,input,{pname},hor4,values,IntegerPolyRootReplay.eval]\n  ring\n'
   emitL('Word'+tag+str(k),[data],b,['NormNum','Ring'])
  b=Op+'variable {K : Type*} [Field K] [CharZero K]\n'
  b+=f'\ntheorem fit{tag} (g v : K) : Fits {L} g {t} {u2} v {pname} := by\n  refine ⟨pair{tag}_0 g v,pair{tag}_1 g v,?_⟩\n  intro i\n  fin_cases i\n'
  b+=cases(6,lambda i:f'exact word{tag}_{i} g v',2)
  emitL('Fits'+tag,['Pair'+tag]+['Word'+tag+str(k)for k in range(3)],b,['FinCases'])
  dest=('h'if long else'f')+S;actual=hH if long else fF
  for stage in range(2):
   b=O+'open MarkedProjection\nvariable {K : Type*} [Field K]\n'
   for k in range(5*stage,5*stage+5):
    d,j,p,q,z,y,x,w=[norm(pt(r,k))for r in P];B=(p*(d*y+j*w)+(d*z+j*x)*q+norm(pt(actual,k))).bit_length()+1
    b+=f'\nset_option maxHeartbeats 1000000 in\ntheorem check{tag}Pt{k} : equalCheck (2^{B}) (gateAtPoint {pname} {k}) (.atom (fix10 {k} {dest}))=true := by decide\n'
   emitL('Pts'+tag+str(stage),[data],b)
  b=O+'open MarkedProjection\nvariable {K : Type*} [Field K] [CharZero K]\n'
  b+=f'\ntheorem form{tag} (g v : K) : form (input {pname} g v)=hor10 v (values g {dest}) := by\n  apply fit_form _ _ g _ v\n  intro i\n  fin_cases i\n'
  b+=cases(10,lambda k:f'exact eq_of_packed g check{tag}Pt{k}',2)
  b+=f'\ntheorem pay{tag} '+f'(g v : K) (ng : g≠0) (q : localFlag {L} g {t} {u2}=0) : hor10 v (values g {dest})=0 :=\n  (form{tag} g v).symm.trans (lift_gate _ ng {pname} (fit{tag} g v) q)\n'
  emitL('Gate'+tag,['Fits'+tag]+['Pts'+tag+str(k)for k in (0,1)],b,['FinCases'])
 b=O+'\n'
 for f in ['U','W','V']:b+=seq(f.lower()+S,obj[f])+'\n'
 b+=f"def {target(s)} : ZP := shift [{obj['target']}] {obj['gPower']}\n"
 emitL('Witness'+S,[data],b)
 parms=' '.join(i+S for i in ['m','u','h','w','f','v'])
 for bch in range(4):
  b=O
  for k in range(3*bch,3*bch+3):
   n=sum(norm(p)*norm(q) for X,Y in [('M','U'),('F','V'),('H','W')]for i,p in enumerate(obj[X])for j,q in enumerate(obj[Y])if i+j==k)+(abs(obj['target'])if k==0 else 0)
   b+=f'\nset_option maxRecDepth 4096 in\nset_option maxHeartbeats 1800000 in\ntheorem packed{S}Row{k} : equalCheck {1<<(n.bit_length()+1)} (mixedExpr {parms} {k}) (.atom (rowTarget {target(s)} {k}))=true := by decide\n'
  emitL('Row'+S+str(bch),['Witness'+S],b)
 b=O+'variable {K : Type*} [Field K] [CharZero K]\n'
 b+=f'\nomit [CharZero K] in\ntheorem sum{S} (g x : K) : hor4 x (values g m{S})*hor9 x (values g u{S})+hor10 x (values g h{S})*hor3 x (values g w{S})+hor10 x (values g f{S})*hor3 x (values g v{S})=IntegerPolyRootReplay.eval {target(s)} g := by\n  apply original_sum\n  intro i\n  fin_cases i\n'
 b+=cases(12,lambda k:f'exact eq_of_packed g packed{S}Row{k}',2)
 b+=f'\nset_option maxRecDepth 4096 in\ntheorem noFace{S} (g v : K) (ng : g≠0) (m : rawM g (g*{s}) (g*v)=0)\n    (f : localFlag false g (g*{s}) (g*v)=0) (h : localFlag true g (g*v) (g*{s})=0) : False := by\n'
 b+=f'  have vM:=mass{S} g v\n  rw [m,mul_zero] at vM\n  have zM:=(mul_eq_zero.mp vM.symm).resolve_left (pow_ne_zero 6 ng)\n  have z:=sum{S} g v\n  rw [zM,pay{S}L g v ng h,pay{S}S g v ng f,zero_mul,zero_add,zero_mul,zero_add,zero_mul] at z\n'
 b+=f"  change 0=IntegerPolyRootReplay.eval (shift [{obj['target']}] {obj['gPower']}) g at z\n  rw [eval_shift] at z\n  have n : IntegerPolyRootReplay.eval [{obj['target']}] g≠0:=by norm_num [IntegerPolyRootReplay.eval]\n  exact (mul_ne_zero (pow_ne_zero _ ng) n) z.symm\n"
 emitL('No'+S,['Gate'+S+'S','Gate'+S+'L']+['Row'+S+str(b)for b in range(4)],b,['FinCases','NormNum'])
print('Two fixed short ratios, four oriented charts, 24 literal one-head reads, eight measured clock components, two no-mark reads; forty degree-preserving interpolation checks, twenty-four original coefficient identities.')
print(len(files),'generated Lean sources; module content census',hashlib.sha256('\n'.join(n+' '+h for n,h in files.items()).encode()).hexdigest()+'.')
