from emit_local import save,words,site,names,cellData,coordtag,rules,trees
from itertools import combinations
uniq={};lookup={}
for k,t in trees.items():
 s,m=k.split(':')
 if len(s)!=4:continue
 rec=repr(t)
 if rec not in uniq:uniq[rec]=(len(uniq),t)
 lookup[k]=uniq[rec][0]
def used(t):
 e,bs=t
 return {e}|set().union(*(used(v)for _,_,v in bs))
for h,tree in uniq.values():
 un=used(tree);needed=sorted({w for w,ctx in un}); ims=sorted({int(names[q][1:])//8 for q in un})
 b='theorem chamber'+str(h)+' {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)\n'
 for w in needed:b+='    (h'+site(w)+' : genuine g clock '+site(w)+')\n'
 b+='    : False := by\n'
 def proof(t,ass,indent):
  key,bs=t;w,ctx=key; nn=names[key];P,K,d,args=cellData[key]; ranks=list(map(int,w[0]+w[1]))+([0]if len(w[0]+w[1])==2 else [])
  fresh=['(0:K)' if not n else '(clock '+str(n)+')'for n in ranks]
  pre=['True.intro' if fr else '(by simp [Rule.a,Rule.b,Rule.c,Axis.paid,vZero,ClockValue.fits,eval])' if t is None else ass[n]for n,(fr,t) in zip(ranks,args)]
  # Avoid unfolding projections or the entire concrete rule at the dummy clock.
  for i,v in enumerate(args):
   if v==(False,None):pre[i]='(show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval])'
  indent0=' '*indent;ans=indent0+'have step := '+nn+'.sound checked'+nn+' g '+' '.join(fresh)+' root '+' '.join(pre)+' h'+site(w)+'\n'
  ans+=indent0+'rcases step with found|found|found\n'
  for n,(fr,val) in zip(ranks,args):
   if not fr:ans+=indent0+'· exact found\n'
   else:
    indexed=next(i for i,t,v in bs if i==n)
    subtree=next(v for i,t,v in bs if i==n)
    # Name determined by physical height, not by successive reuse of `found`.
    nm='given'+str(n)
    ans+=indent0+'· have '+nm+' : '+coordtag[val]+'.fits g (clock '+str(n)+') := found\n'
    ans+=proof(subtree,{**ass,n:nm},indent+2)
  return ans
 b+=proof(tree,{},2)
 save('SDIRK8NinthChamber'+str(h).zfill(2),['SDIRK8NinthClockRules'+str(k).zfill(2)for k in ims],b)
if __name__=='__main__':print('genuine distinct branch trees',len(uniq),'all thirty placements',len(lookup))
