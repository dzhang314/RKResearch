"""Exact full-sweep enclosure of 1-ell*t+L2_2."""
from pathlib import Path
here=Path(__file__).resolve().parent
base=here.parent/'dirk11-thirteen-native-ordinary-samples'/'generate_guards.py'
s=base.read_text().split("lines.append('end RKResearch")[0]
a=s.index('targets=');b=s.index('rev=',a)
s=s[:a]+"targets={'ellLive':85,'tLive':116,'leadingLive':125}\n"+s[b:]
s=s.replace('Contact.OrdinaryGuards','Contact.WedgeGuard')
e={'__file__':str(base)};exec(s,e)
lines,nums,b=[e[k] for k in ('lines','nums','b')]
I=e['scope']['I']
temp=nums[85]*nums[116]
views=[('one',I(1)),('prod',temp),('neg',-temp),
       ('partial',I(1)-temp),('wedge',I(1)-temp+nums[125])]
for name,v in views:lines.append(f'def {name}Box : Box := {b(v)}')
sg=views[-1][1].sign();assert sg
sign='negative_of_box' if sg<0 else 'positive_of_box'
ne='ne' if sg<0 else "ne'"
lines += [f'''
noncomputable def multiplier (x : Inputs) := 1-v85 x*v116 x+v125 x

theorem multiplier_live {{x : Inputs}} (d : Sweep.Domain x) : multiplier x≠0 := by
  have c₁ := const_exact (b:=oneBox) (n:=1) (d:=1) (by decide +kernel)
  have p := mul_sound (c:=prodBox) (c85 d) (c116 d) (by decide +kernel)
  have n := neg_exact (c:=negBox) p (by decide +kernel)
  have q := add_exact (c:=partialBox) c₁ n (by decide +kernel)
  have c := add_exact (c:=wedgeBox) q (c125 d) (by decide +kernel)
  have e : wedgeBox.covers (multiplier x) := by simpa [multiplier,sub_eq_add_neg] using c
  exact ({sign} e (by decide +kernel)).{ne}

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.WedgeGuard

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.Contact.WedgeGuard.multiplier_live
''']
out=here.parent.parent/'lean/RKCert/ReviewedNative/DIRK11RealSecondWedgeGuard.lean'
out.write_text('\n'.join(lines).rstrip()+'\n')
print('Wedge exact enclosure sign',sg)
