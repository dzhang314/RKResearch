from certificate import *
from collections import defaultdict
def output():
 inds,cc,p=certificate()
 assert [dot(cc,[Fh[t][j]for t in range(37)])==Z for j in range(15)]==[True]*14+[False]
 req=set(inds)
 while True:
  orig=set(req);req.update(j for i in orig for j in T[i])
  if orig==req:break
 req=sorted(req);act=sorted({j for i in req for j in T[i]})
 D=lcm(*(d for row in A for _,d in row));H=lcm(*(d for _,d in cc))
 z=['import Init','namespace ERK11StepanovAncestry','set_option maxRecDepth 30000','set_option maxHeartbeats 0','structure K where', *['  v'+str(i)+' : Int'for i in range(8)],'deriving DecidableEq','def zero : K := ⟨0,0,0,0,0,0,0,0⟩','def one : K := ⟨1,0,0,0,0,0,0,0⟩']
 z.append('def add (a b : K) : K := ⟨'+','.join(f'a.v{i}+b.v{i}'for i in range(8))+'⟩')
 z.append('def scale (n : Int) (a : K) : K := ⟨'+','.join(f'n*a.v{i}'for i in range(8))+'⟩')
 m=[[]for i in range(8)]
 for i in range(8):
  for j in range(8):
   u=mul((tuple(int(k==i)for k in range(8)),1),(tuple(int(k==j)for k in range(8)),1))
   for h,k in enumerate(u[0]):
    if k:m[h].append((str(k)+'*'if k!=1 else '')+f'a.v{i}*b.v{j}')
 z.append('def mul (a b : K) : K := ⟨'+',\n'.join('+'.join(v)for v in m)+'⟩')
 def lit(q,f):
  v,d=q;assert f%d==0
  if v==N:return 'zero'
  return '⟨'+','.join(str(t*(f//d))for t in v)+'⟩'
 def table(name,a,vals):
  z.append('def '+name+' : '+' → '.join(['Nat']*a+['K']))
  for ks,v in vals:
   if v!='zero':z.append('  | '+', '.join(map(str,ks))+' => '+v)
  z.append('  | '+', '.join(['_']*a)+' => zero')
 table('low',2,[((i,j),lit(a,D))for i,rr in enumerate(A)for j,a in enumerate(rr)])
 table('h',2,[((t,i),lit(Fh[t][i],D**(ns[t]-1)))for t in req for i in range(15)])
 table('act',2,[((t,i),lit(Eh[t][i],D**ns[t]))for t in act for i in range(15)])
 table('aliasCoeff',1,[((i,),lit(cc[i],H))for i in inds])
 z.extend([f'def denom : Int := {D}',f'def hden : Int := {H}','def nodes : List Nat := List.range 15','def computeAct (t n i : Nat) : K := scale (Int.ofNat n) ((List.range i).foldl (fun w j => add w (mul (low i j) (h t j))) zero)'])
 for t in req:
  v='one'
  for u in T[t]:v=f'(mul {v} (act {u} i))'
  z.append(f'theorem prof{t} : nodes.all (fun i => decide (h {t} i = {v})) = true := by decide +kernel')
 for t in act:
  z.append(f'theorem tap{t} : nodes.all (fun i => decide (act {t} i = computeAct {t} {ns[t]} i)) = true := by decide +kernel')
 z.append('def realAlias (i : Nat) : K := '+''.join(f'(add (scale (denom^{6-ns[t]}) (mul (aliasCoeff {t}) (h {t} i))) 'for t in inds)+'zero'+')'*len(inds))
 z.append('theorem firstFourteen : (List.range 14).all (fun i => decide (realAlias i = zero)) = true := by decide +kernel')
 z.append('theorem variesAtFifteen : realAlias 14 ≠ zero := by decide +kernel')
 for n,w in enumerate([0,1,-14,56,-84,42],1):
  ids=[t for t in inds if ns[t]==n]
  sm=''.join(f'(add (aliasCoeff {t}) 'for t in ids)+'zero'+')'*len(ids)
  z.append(f'theorem nominal{n} : scale 42 {sm} = scale (({w})*hden) one := by decide +kernel')
 z.append('end ERK11StepanovAncestry')
 return '\n'.join(z)+'\n'
if __name__=='__main__':Path(__file__).with_name('AncestryAlias.lean').write_text(output())
