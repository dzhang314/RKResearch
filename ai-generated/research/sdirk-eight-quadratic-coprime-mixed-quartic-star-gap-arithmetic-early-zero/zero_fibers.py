from zero_arithmetic import *
def coeffs(q,n,k):
 jj=1 if k==2 else 2;rr={}
 for e,a in q.to_dict().items():
  assert not (e[0] or e[3] or e[4]);w=rr.setdefault(e[k],{});w[e[jj]]=a
 return [(U([rr.get(i,{}).get(j,0) for j in range(1+q.degrees()[jj])])%U(n)) for i in range(1+q.degrees()[k])]
def quo(E,a,b):
 b=E.mon(b);a=E.tr(list(a));qs=[U([])]*(len(a)-len(b)+1)
 while len(a)>=len(b):
  k=len(a)-len(b);v=a.pop();qs[k]=v
  for j,z in enumerate(b[:-1]):a[k+j]-=E.mul(v,z)
  a=E.tr(a)
 assert not a;return E.mon(qs)
def components(i):
 h,fs,rs,oldGs=apr(i);g0=rs[0]
 for r in rs[1:]:g0=g0.gcd(r)
 if i==4:
  _,_,gs=zero4();jj=1
 else:
  *_,gs=zero5();jj=2
  out=[]
  for l,q in gs:
   ds={h[3] for h in q.to_dict()};assert len(ds)==1
   out.append((l,rv(q*v/2) if ds=={1} else q))
  gs=out
 for n,m in g0.factor()[1]:
  E=NF(n);parents=[coeffs(q,n,jj) for q in (h,*fs)];w=E.mon(parents[0]);d0=len(w)-1
  for q in parents[1:]:w=E.gcd(w,q)
  dd=len(w)-1;cuts=[]
  for la,gg in gs:
   if len(w)<=1:break
   gc=E.gcd(w,coeffs(gg,n,jj))
   while len(gc)>1:
    cuts.append((la,len(gc)-1));w=quo(E,w,gc);gc=E.gcd(w,coeffs(gg,n,jj))
  print('all original remaining coordinates with exact source guard intersections',i,n.degree(),m,d0,dd,cuts,'residual degree',len(w)-1,flush=True);assert len(w)==1
if __name__=='__main__':components(int(os.environ.get('RK8_SITE','4')))
