from source import *
def at(a,p,g):
 d=defaultdict(int)
 for(i,j,k),z in a.to_dict().items():d[j,k]=(d[j,k]+int(z)*pow(g,int(i),p))%p
 return d
def two(z,p,g,hv,k):
 d=at(z,p,g);sp=[hv**i for i in range(max(j for j,b in d)+1)];pp=[k**i for i in range(max(j for b,j in d)+1)];return sum((a*sp[j]*pp[b]for(j,b),a in d.items()),hv-hv)
def relations(z):
 data=json.loads((R/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/controls.json').read_text());out=[]
 for row in data['data']:
  p,g=row['p'],row['g'];F0=F(row['D'],p);assert F0.degree()==540 and F0.gcd(F0.derivative()).is_one();cf=at(z[-1],p,g);ct=[(a,b,w)for(a,b),w in cf.items()if w];chk=F([1],p);comb0=F([],p);parts=[]
  for rr in row['parts']:
   h=F(rr['f'],p);hf=h.factor()[1];assert len(hf)==1 and hf[0][0]==h and hf[0][1]==1;K=so.oldf.openfield(h,p);u=so.oldf.coord(K,h,p);v=so.oldf.image(K,h,p,rr['v']);assert u!=v;s=u+v;t=u*v
   for pol in z[:2]:assert two(pol,p,g,s,t).is_zero()
   sp=[s**i for i in range(44)];pp=[t**i for i in range(41)];val=sum((w*sp[a]*pp[b]for a,b,w in ct),K(0));assert not val.is_zero();parts.append(h.degree());chk*=h
   r,rem=divmod(F0,h);assert rem.is_zero();one,iv,_=r.xgcd(h);assert one.is_one();comb0+=r*((iv*F(list(map(int,val.to_list())),p))%h)
  assert chk==F0*pow(int(F0.leading_coefficient()),-1,p);comb0%=F0;assert comb0.gcd(F0).is_one();print('complete original S/G section, no alternate fourth zero',p,g,'ordered degrees',parts,'sum',sum(parts),flush=True);out.append({'p':p,'g':g,'f':list(map(int,F0)),'w':list(map(int,comb0))})
 return out
