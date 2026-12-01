"""Finite leading-coefficient checks for all four exact projections at all eighteen infinity branches."""
from pathlib import Path
import json,sys
R=Path(__file__).resolve().parent;n='SDIRK8DepthNineSourceAffineInfinity';dst=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
z=json.loads((R/'controls.json').read_text());p=z['p'];assert p==1009
s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\n'
vs=[[]for _ in range(4)];ns=[[]for _ in range(4)];names=[]
for c in z['faces']:
 d=len(c['f'])-1;assert d in [1,2] and c['f'][-1]==1;f=c['f'];eq=[]
 for j in range(4):
  cs=c['coeffs'][j]+[0]*2;a,b=cs[:2];norm=c['norms'][j];vs[j].append(str(d)+' * '+str(-c['vals'][j]));ns[j].append(str(norm))
  if d==1:form=str(a);assert b==0
  else:form='('+str(a)+' * '+str(a)+' + '+str(p-f[1])+' * '+str(a)+' * '+str(b)+' + '+str(f[0])+' * '+str(b)+' * '+str(b)+')'
  eq.append('('+form+' % '+str(p)+' == '+str(norm)+') && (0 < '+str(norm)+')')
 h='fragment'+str(len(names));names.append(h);s+='def '+h+' : Bool :=\n  '+' &&\n  '.join(eq)+'\n\n'
for j in range(4):
 h='projection'+str(j);names.append(h);s+='def '+h+' : Bool :=\n  (42 * '+str(z['vg'][j])+' + '+' + '.join(vs[j])+' == '+str(z['gs'][j])+') &&\n  (('+str(z['lc'])+' ^ '+str(z['vg'][j])+' * '+' * '.join(ns[j])+') % '+str(p)+' == '+str(z['leading'][j])+') && (0 < '+str(z['leading'][j])+')\n\n'
s+='theorem allInfinityLeadingTerms : ('+' && '.join(names)+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.allInfinityLeadingTerms\n'
if '--emit'in sys.argv:dst.write_text(s)
else:assert dst.read_text()==s
print('kernel source checks all eighteen branches, four valuation sums and leading-unit products')
