"""Account for all unlabelled terminal contact clusters on the genuine H(s)=0 cubic without selecting approximate roots."""
from source_orders import *
def qrf(E,a,b):
 b=E.mon(b);a=E.tr(list(a));d=len(a)-len(b);qs=[U([])]*max(0,d+1)
 while len(a)>=len(b):
  k=len(a)-len(b);v=a.pop();qs[k]=v
  for j,z in enumerate(b[:-1]):
   if z and v:a[k+j]-=E.mul(v,z)
  a=E.tr(a)
 return E.tr(qs),a
def group(E,n):
 gs=source_guards();W=E.tr(oldg(gs['Wt'],n));Sp=E.tr(oldg(gs['St'],n));z=E.tr(oldg(gs['z'],n))
 hw=quo(E,E.mon(W),E.gcd(W,[i*c for i,c in enumerate(W) if i]));h2=E.gcd(hw,Sp);h3=E.gcd(h2,z);hs=[quo(E,hw,h2),quo(E,h2,h3),h3]
 print('original quartic terminal squarefree boundary families at cubic head',n.degree(),len(W)-1,len(hw)-1,[len(t)-1 for t in hs],flush=True)
 return hs
def derows(rr,cap,E):
 rr=[U(p) for p in rr];out=[]
 for a in range(cap):
  out.append(E.tr([p%E.n for p in rr]));rr=[p.derivative()/(a+1) for p in rr]
 return out
def check(rr,hs,goals,E,tag):
 L=derows(rr,max(goals),E);print('computed original parameter derivatives',tag,flush=True)
 for no,(h,g) in enumerate(zip(hs,goals)):
  largest=g;st=time.monotonic()
  for a in range(g):
   z=list(L[a])
   if not z:continue
   for j in range(largest-a):
    q,r=qrf(E,z,h)
    if r:
     largest=min(largest,j+a);break
    z=q
  print('original total-local source order',tag,no,len(h)-1,'at least',largest,'goal',g,'sec',round(time.monotonic()-st,2),flush=True)
  yield largest
def run(i=5):
 n=sectors('fourth')[28][0];A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();assert un(H).numer().gcd(n).degree()==n.degree();ef=NF(n);hs=group(ef,n)
 if i!=5:raise ValueError('extend target bounds for other grades separately')
 F=dz(placement(i)[-1]);G=dz(save_pair(0));fg=list(check(F,hs,[2,2,4],ef,'true sixth'));gg=list(check(G,hs,[8,1,16],ef,'true rear'))
 print('complete direct first-order contact length lower',i,sum((len(h)-1)*a*b for h,a,b in zip(hs,fg,gg)),flush=True)
if __name__=='__main__':run(int(os.environ.get('RK8_SITE','5')))
