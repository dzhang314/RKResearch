"""Bounded native verifier for heavy families. The page tests work on literal
roles. A separate small kernel test checks membership for EVERY role requested
by the original finite type, without assuming that the page enumeration is
complete. No role predicate is replaced by a check on its hash.
"""
from emit_structural import head, end, pre, src, sha256, sys, pred
from collections import Counter
L=[0,1,1,2,3]+[0]*12
H=[0]*5+[9,6,4,2,1]+[0]*12
def run(args):
 assert args in (['--emit'],['--check'])
 out={};seen=set();report=[];ordered=[];pfx='SDIRK9Graded'
 helper=pfx+'RoleMembership'
 body='''def PaidMember (xs : List Role) (g : Role) : Prop := g∈xs

theorem member_paid (xs : List Role) (paid : xs.all casePaid=true) (g : Role)
    (h : PaidMember xs g) : casePaid g=true := List.all_eq_true.mp paid g h

theorem low_members (n : Nat) (xs : List Role) (paid : xs.all casePaid=true)
    (h : LowAt (PaidMember xs) n) : LowAt (fun g=>casePaid g=true) n := by
  intro a
  obtain ⟨hf,hp,hs⟩ := h a
  exact ⟨fun i=>member_paid _ paid _ (hf i),
    fun b i e=>⟨member_paid _ paid _ (hp b i e).1,member_paid _ paid _ (hp b i e).2⟩,
    member_paid _ paid _ hs⟩

theorem mid_members (i j : Nat) (xs : List Role) (paid : xs.all casePaid=true)
    (h : MidAt (PaidMember xs) i j) : MidAt (fun g=>casePaid g=true) i j := by
  intro a b
  obtain ⟨hs,ht⟩ := h a b
  exact ⟨fun e k=>member_paid _ paid _ (hs e k),
    fun e=>⟨fun k=>member_paid _ paid _ ((ht e).1 k),fun t=>member_paid _ paid _ ((ht e).2 t)⟩⟩

theorem back_members (n k : Nat) (xs : List Role) (paid : xs.all casePaid=true)
    (h : BackAt (PaidMember xs) n k) : BackAt (fun g=>casePaid g=true) n k := by
  intro a t
  obtain ⟨hs,ht⟩ := h a t
  exact ⟨fun i=>member_paid _ paid _ (hs i),fun b i=>member_paid _ paid _ (ht b i)⟩
'''
 out[helper]=head(pre+'ActualChecks')+body+end;counts=Counter()
 def handle(label,ids,rs):
  tag=label+''.join(map(str,ids));rolemod=pre+'Structural'+tag
  assert len(rs)==len(set(rs));assert not (seen&set(rs));seen.update(rs);counts[label]+=len(rs)
  if len(rs)<=50 and tag not in ('Back72','Back81'):
   ordered.append(rolemod);report.append((tag,len(rs),0));return
  num=[];parts=[]
  for i in range(0,len(rs),12):
   name=tag+f'Part{i//12:02}';mod=pre+'Literal'+name;var='literal'+name;po='checked'+name
   seq=rs[i:i+12]; opts='set_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n'
   out[mod]=head(pre+'ActualChecks')+opts+f'def {var} : List Role := ['+', '.join(seq)+']\n\n'+f'theorem {po} : {var}.all casePaid=true := by decide +kernel\n'+end
   num.append(mod);parts.append((var,po));ordered.append(mod)
  labelVar='listed'+tag;s=head(helper,*num)+opts
  s+=f'private def {labelVar} : List Role := '+' ++ '.join(v for v,_ in parts)+'\n'
  paidVar='paid'+tag;s+=f'private theorem {paidVar} : {labelVar}.all casePaid=true := by\n  simp only [{labelVar},List.all_append,Bool.true_and,'+','.join(x for _,x in parts)+']\n\n'
  fam=label+'At';idstr=' '.join(map(str,ids))
  s+=f'theorem structural{tag} : {fam} {pred} {idstr} := by\n'
  s+=f'  apply {label.lower()}_members {idstr} {labelVar} {paidVar}\n  unfold {fam} PaidMember\n  decide +kernel\n'
  out[rolemod]=s+end;ordered.append(rolemod)
  report.append((tag,len(rs),len(parts)))
 for n in range(1,5):
  rs=[]
  for a in range(L[n]):
   rs += [f'.forward {n} {a} {i}' for i in range(13)]
   for flag in ('false','true'):
    for i in (1,3,6,8,10):rs+=[f'.pairMix {flag} {n} {a} {i}',f'.pairSum {flag} {n} {a} {i}']
   rs+=[f'.smallOut {n} {a}']
  handle('Low',(n,),rs)
 for i in range(1,5):
  for j in range(1,5):
   rs=[]
   for a in range(L[i]):
    for b in range(L[j]):
     arg=f'{i} {j} {a} {b}'
     if i+j<=4:rs +=[f'.smallJoin {arg} {h}'for h in range(14)]
     else:
      rs +=[f'.midVec {arg} {h}'for h in range(14)]
      rs +=[f'.midRow {arg} {t}'for t in range(H[i+j])]
   handle('Mid',(i,j),rs)
 for n in range(5,10):handle('Src',(n,),[f'.dualSrc {n} {h}'for h in range(14)])
 for n in range(5,10):
  for k in range(1,5):
   rs=[]
   for a in range(L[k]):
    for t in range(H[n+k]):
     arg=f'{n} {k} {a} {t}';rs +=[f'.adjoint {arg} {h}'for h in range(13)]
     for flag in ('false','true'):rs +=[f'.dualJoin {arg} {flag} {h}'for h in range(14)]
   handle('Back',(n,k),rs)
 assert len(seen)==2399
 for nm,s in out.items():
  p=src/(nm+'.lean');bits=s.encode()
  if args==['--emit']:p.write_bytes(bits)
  else:assert p.read_bytes()==bits,nm
 for nm in [helper,*ordered,pre+'AllStructure']:
  p=src/(nm+'.lean');print(sha256(p.read_bytes()).hexdigest(),nm,len(p.read_bytes()))
 print('original dense roles',len(seen),'by type',dict(counts),'heavy family pages',sum(k for _,_,k in report),'families',len(report))
if __name__=='__main__':run(sys.argv[1:])
