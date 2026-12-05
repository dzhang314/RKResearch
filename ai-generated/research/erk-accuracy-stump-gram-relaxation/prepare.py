"""Frozen method panel: reuse exact prior coefficients and ODE observation identifiers."""
from core import *
from gram import *
def main():
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--source');a=ap.parse_args()
 F=Path(a.source)/'panels.json.gz' if a.source else BASE.parent/'norm-envelope/panels.json.gz';P=gzread(F)
 profiles={};methods=[]
 def add(e,n,record):
  e=list(map(Q,e));L=sum(map(abs,e));assert L>0
  c=[x/L for x in e];sg=1 if next(v for v in c if v)>0 else -1;c=[sg*x for x in c]
  s=json.dumps({'grade':n,'relativeConventional':list(map(str,c))},sort_keys=True,separators=(',',':'))
  h=hashlib.sha256(s.encode()).hexdigest()[:20]
  if h in profiles:assert profiles[h]['coefficients']==list(map(str,c)) and profiles[h]['grade']==n
  else:profiles[h]={'grade':n,'coefficients':list(map(str,c)),'scalarLower':str(scalar_lower(c,n))}
  methods.append(dict(record,profile=h,L1=str(L),canonicalSign=sg))
 for label,z in P.items():
  for name,t in z['tables'].items():
   p=t['p'];n=p+1
   # All p4-p7 panels and named published p8 pairs. Avoid exponential
   # high-grade Gram matrices and no post-result method selection.
   if label=='matched-high' and not (p==7 or (p==8 and t['panel']=='published')):continue
   T=load(t);A,W=scaled_weights(T,n)
   for j,row in enumerate(W[:p],1):assert all(fac(v)*w==A**j for v,w in zip(trees(j),row))
   e=[(Q(w,A**n)-Q(1,fac(v)))/sym(v)for v,w in zip(trees(n),W[-1])]
   add(e,n,{'panel':label,'method':name,'order':p,'pedigree':t['pedigree'],'kind':t['kind']})
 # Frozen mathematical controls; they are not empirical methods.
 for n in (2,3,4):
  e=[Q((-1)**i*(i+1))for i in range(len(trees(n)))]
  add(e,n,{'panel':'exact-control','method':f'grade-{n}-arbitrary','order':n-1,'pedigree':'manufactured','kind':'control','expectedNormalizedSquared':'1'})
 for n in (5,6,7):
  for sign in (1,-1):
   e=[Q(0)]*len(trees(n))
   for t,c in zip(sign_profile(n),(1,1,1,sign)):e[grad(n)[t]]=Q(c)
   add(e,n,{'panel':'exact-control','method':f'grade-{n}-four-profile-{"plus"if sign==1 else "mixed"}','order':n-1,
       'pedigree':'manufactured','kind':'control','expectedNormalizedSquared':str(Q(1)if sign==1 else Q(1,2))})
 O={'profiles':profiles,'methods':methods,'sourceSHA256':sha(F),'sourcePacket':'erk-accuracy-derivative-minimax-envelope',
   'scope':'All existing embedded outputs and p4 optimizer panel, high-R p7 all and p8 named published; exact controls separate. No new measured ODE solves.'}
 gzwrite(BASE/'profiles.json.gz',O)
 design={'methodRecords':len(methods),'uniqueProfiles':len(profiles),'grades':{str(n):sum(v['grade']==n for v in profiles.values())for n in range(2,10)},
  'geometry':[Geometry(n).record()for n in range(2,10)],'sourceSHA256':sha(F)}
 dump(BASE/'design.json',design)
 (BASE/'DESIGN.sha256').write_text(''.join(sha(BASE/n)+'  '+n+'\n'for n in ('profiles.json.gz','design.json')))
 print(design['methodRecords'],design['uniqueProfiles'],design['grades'])
 print('scalar exact',sum(Q(v['scalarLower'])==1 for v in profiles.values()))
if __name__=='__main__':main()
