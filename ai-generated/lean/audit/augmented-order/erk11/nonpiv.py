from pathlib import Path
import json, re
P=Path('core/RKCert/ReviewedNative')
base=P/'ERK11AugmentedTransforms.lean'
s=base.read_text().replace('public import RKCert.ReviewedNative.ERK11AugmentedBranches1','public import RKCert.ReviewedNative.AugmentedPacketPivots\npublic import RKCert.ReviewedNative.ERK11AugmentedBranches1')
end='end\nend RKResearch.Certified.Graded.AugmentedOrder.OrderEleven'
i=s.index(end)
J=json.load(open('rational.json')); maxN=11
base.write_text(s[:i]+''.join(f'''def nonpivot{n} : Fin {24-len(G)} → Fin 24 :=
  fun i => (#[{', '.join(map(str,sorted(set(range(24))-set(next(j for j,x in enumerate(r) if x) for r in G))))}] : Array (Fin 24))[i.val]!

''' for n,G in enumerate(J['G'],1))+s[i:])
for f in P.glob('ERK11AugmentedChecks*.lean'):
 s=f.read_text().replace('public section','public section\n\nopen scoped BigOperators',1)
 while re.search(r'^theorem closure(\d+)_(\d+)_ok :',s,re.M):
  m=re.search(r'^theorem closure(\d+)_(\d+)_ok :',s,re.M); a,b=map(int,m.groups()); n=a+b
  origName=f'closure{a}_{b}_ok'; mm=s.index('  decide +kernel',m.start())+len('  decide +kernel')
  args=f'(i : Fin (packets {a}).rank) (j : Fin (packets {b}).rank)'
  component=f'((packets {a}).rows i * transforms {b} j)'
  ln = f'''
private theorem projected{a}_{b} : ∀ {args} l,
    (packets {n}).scale * entry (nonpivot{n} l) {component} =
      ∑ k : Fin (packets {n}).rank, entry ((packets {n}).pivot k) {component} *
        entry (nonpivot{n} l) ((packets {n}).rows k) := by
  decide +kernel

theorem _checked__{origName} : ∀ {args}, (packets {n}).rep {component} :=
  fun i j => IntegerPacket.rep_of_nonpivots _ nonpivot{n} diag{n} cover{n} _ (projected{a}_{b} i j)'''
  prefix = ''
  if f'private theorem diag{n} :' not in s:
   prefix = f'''private theorem diag{n} : ∀ i j, entry ((packets {n}).pivot i) ((packets {n}).rows j) =
    if j=i then (packets {n}).scale else 0 := by
  decide +kernel

private theorem cover{n} : ∀ j, (∃ i, (packets {n}).pivot i=j) ∨
    (∃ i, nonpivot{n} i=j) := by
  decide +kernel

'''
  s=s[:m.start()]+prefix+ln+s[mm:]
 f.write_text(s.replace('_checked__',''))
