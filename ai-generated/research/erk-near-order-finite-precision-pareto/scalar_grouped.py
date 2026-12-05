"""Scalar weighted operation energies on the grouped exact operation representation."""
from families import *
D=json.loads((BASE/'design.json').read_text());TABS=gzread(BASE/'tableaux.json.gz');MODELS=json.loads((BASE/'models.json').read_text());HS=sorted({Q(a)for m in MODELS for a in m['hs']})
def group_energy(T,z,PV):
 A,b=T;P,V,R=PV;f=[poly(p,z)for p in P];w=[poly(p,z)for p in V];e=Q(0)
 def pair(s,a,x,y):
  d=y-x;p=s*x;r=a*d;v=Q(0)
  # Uniform relative-phase model, exact difference by safely interior
  # Sterbenz relation on nearby binary operands of same sign.
  if not (x*y>0 and Q(501,1000)*abs(x)<abs(y)<Q(1999,1000)*abs(x)):v+=r*r
  if not power(s):v+=p*p
  if not power(a):v+=r*r
  if p and r:v+=(p+r)**2
  return p+r,v
 for i,row in enumerate(A):
  if not any(row):continue
  if len(row)==1:
   a=row[0];ss=a*f[0];v=Q(0)if power(a)else ss*ss
  else:
   ss,v=pair(row[0]+row[1],row[1],f[0],f[1])
   for j,a in enumerate(row[2:],2):
    if not a:continue
    r=a*f[j]
    if not power(a):v+=r*r
    if ss:v+=(ss+r)**2
    ss+=r
  e+=(w[i]*z)**2*v+(w[i]*f[i])**2
 ss=Q(0);v=Q(0)
 for j,a in enumerate(b[:-2]):
  if not a:continue
  r=a*f[j]
  if not power(a):v+=r*r
  if ss:v+=(ss+r)**2
  ss+=r
 r,ww=pair(b[-2]+b[-1],b[-1],f[-2],f[-1]);v+=ww
 if ss and r:v+=(ss+r)**2
 ss+=r;e+=v
 return math.sqrt(float(e/(6*ss*ss)))if ss else None
def main():
 o={}
 for n,a in TABS.items():
  if a['kind']!='near':continue
  T=load(a);P=polynomials(T);x={'ideal':{str(h):group_energy(T,-h,P)for h in HS},'formats':{}}
  for q in D['precisions']:
   r={}
   for k,U in [('sameGrouped',roundT(T,q)),('groupedIntent',grouped(T,q))]:
    P=polynomials(U);r[k]={str(h):group_energy(U,-h,P)for h in HS}
   x['formats'][str(q)]=r
  o[n]=x
 gzwrite(BASE/'scalar-grouped.json.gz',o);print(len(o),'grouped scalar profiles')
if __name__=='__main__':main()
