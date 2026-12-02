"""Finite, size-indexed Lean structural checks, and the semantic all-size dispatcher.
Each nonempty numeric source consumes only the original symbol tables, the
true role constructor, and its assigned primitive coefficient identity. The
collector never needs a list-of-trees completeness assumption.
"""
from emit import src,pre,sha256,sys
def head(*im):
 return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n' for i in im)+'\n@[expose] public section\n\nnamespace RKResearch.Certified.SDIRK9Graded\n\n'
end='\nend RKResearch.Certified.SDIRK9Graded\n'
pred='(fun g => casePaid g=true)'
def main(args):
 out={};families={}
 for label,fam,settings in [('Low','LowAt',[(n,)for n in range(1,5)]),('Mid','MidAt',[(i,j)for i in range(1,5)for j in range(1,5)]),('Src','SourceAt',[(n,)for n in range(5,10)]),('Back','BackAt',[(n,k)for n in range(5,10)for k in range(1,5)])]:
  for ids in settings:
   tag=''.join(map(str,ids));mod=pre+'Structural'+label+tag;name='structural'+label+tag
   families[label,*ids]=name
   out[mod]=head(pre+'ActualChecks')+'set_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n'+f'theorem {name} : {fam} {pred} '+(' '.join(map(str,ids)))+f' := by\n  unfold {fam}\n  decide +kernel\n'+end
 s=head(*out)
 def grd(k,empty):return f'  | {k} => {empty}\n'
 s+=f'private theorem allLow : ∀ n,LowAt {pred} n\n'
 s+=grd('0','fun a => Fin.elim0 a')
 for i in range(1,5):s+=grd(i,families['Low',i])
 s+=grd('_+5','fun a => Fin.elim0 a')+'\n'
 s+=f'private theorem allMid : ∀ i j,MidAt {pred} i j\n'
 s+=grd('0,_','fun a => Fin.elim0 a')+grd('_,0','fun _ b => Fin.elim0 b')
 for i in range(1,5):
  for j in range(1,5):s+=grd(f'{i},{j}',families['Mid',i,j])
 s+=grd('_+5,_','fun a => Fin.elim0 a')+grd('_,_+5','fun _ b => Fin.elim0 b')+'\n'
 for n in range(5,10):
  s+=f'private theorem allBack{n} : ∀ k,BackAt {pred} {n} k\n'
  s+=grd('0','fun a => Fin.elim0 a')
  for k in range(1,5):s+=grd(k,families['Back',n,k])
  s+=grd('_+5','fun a => Fin.elim0 a')+'\n'
 for nm,body,get in [('allSrc',f'SourceAt {pred} n',lambda n:families['Src',n]),('allBack',f'∀ k,BackAt {pred} n k',lambda n:f'allBack{n}')]:
  s+=f'private theorem {nm} : ∀ n,5≤n → n≤9 → {body}\n'
  for n in range(5):s+=grd(f'{n},h,_','by omega')
  for n in range(5,10):s+=grd(f'{n},_,_',get(n))
  s+=grd('n+10,_,h','by omega')+'\n'
 s+=f'theorem all_roles_paid : CoveredRoles {pred} := ⟨allLow,allMid,allSrc,allBack⟩\n'
 out[pre+'AllStructure']=s+end
 for nm,s in out.items():
  p=src/(nm+'.lean');z=s.encode()
  if args==['--emit']:p.write_bytes(z)
  elif args==['--check']:assert p.read_bytes()==z
  else:raise ValueError(args)
  print(sha256(z).hexdigest(),nm,len(z))
 print('4 forward degrees, 16 small-attachment orientations, 5 output degrees, 20 signed pullback degree pairs')
if __name__=='__main__':main(sys.argv[1:])
