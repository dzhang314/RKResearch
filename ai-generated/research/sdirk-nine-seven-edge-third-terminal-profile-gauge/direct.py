"""All 53,272 individual non-plane rooted trees through order 14 in a genuinely sharp fixture."""
from math import prod
from hashlib import sha256
from functools import lru_cache
def trees(n):
 grades=[[]for _ in range(n+1)];families=[];previous=[]
 def forest(rem,low):
  if rem==0:yield ();return
  for d in range(1,rem+1):
   for k in grades[d]:
    if k>=low:
     for x in forest(rem-d,k):yield(k,)+x
 for k in range(1,n+1):
  add=list(forest(k-1,0));grades[k]=list(range(len(families),len(families)+len(add)));families+=add
 return families,grades
def fixture():
 g=2;s=9;j=2;N=[[0]*10 for _ in range(10)];N[1][0]=3;N[j][0]=-2;N[j][1]=5
 for i in range(3,10):
  N[i]=N[j].copy()
  if i==3:N[i][0]+=2
  else:N[i][i-1]+=1+(i%3);N[i][j]-=1+(i%3)
 # Nonzero terminal->reference-column strict coefficient is retained in the control.
 assert N[s][j]!=0
 return g,j,N,[1,3,0,-2,4,0,-1,3,-2,6]
def shear(N,b,j,a):
 s=len(b)-1;assert a and b[s]%a==0
 NN=[r.copy()for r in N];NN[s]=[N[j][i]+a*(N[s][i]-N[j][i])for i in range(s+1)]
 bb=b.copy();bb[s]//=a;bb[j]+=b[s]-bb[s];assert NN[s][j]==a*N[s][j]and not NN[s][s];return NN,bb
def run(n=14):
 g,j,N,b=fixture();ids,grades=trees(n);s=len(b)-1
 assert list(map(len,grades[1:]))==[1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
 aa=[1,2,-3];tabs=[shear(N,b,j,a)for a in aa]
 T=[[[g*(i==k)+N0[i][k]for k in range(s+1)]for i in range(s+1)]for N0,_ in tabs]
 kernels=[[]for a in aa];V=[[]for a in aa];raw=[[]for a in aa];h=sha256();eqby=[];tall=0
 for order,group in enumerate(grades[1:],1):
  dif=0;ferr=0
  for m in group:
   children=ids[m];vvs=[]
   for trial in range(3):
    vv=tuple(prod(kernels[trial][c][i]for c in children)for i in range(s+1));V[trial].append(vv);vvs.append(vv);kernels[trial].append(tuple(sum(a*b0 for a,b0 in zip(row,vv))for row in T[trial]))
    raw[trial].append(sum(x*y for x,y in zip(tabs[trial][1],vv)))
   ref=vvs[0];d=ref[s]-ref[j];dif+=int(d!=0)
   for a,vv in zip(aa,vvs):assert vv[:s]==ref[:s]and vv[s]-vv[j]==a*d
   assert len({r[-1]for r in raw})==1
   folded=sum(x*y for x,y in zip(b[:s],ref[:s]))+b[s]*ref[j];ferr+=int(folded!=raw[0][-1])
   if order<=7:assert folded==raw[0][-1]
   if len(children)>1 and order<=8:assert folded==raw[0][-1]
   if len(children)>=2 and order<=9 and all(c not in grades[7]for c in children):assert folded==raw[0][-1]
   h.update(str(raw[0][-1]).encode()+b';')
  if order>1:tall=next(m for m in group if ids[m]==(tall,))
  eqby.append((dif,ferr))
  if order==7:tall7=tall
  if order==8:delta=V[0][tall][s]-V[0][tall][j];assert delta!=0
 assert all(a==0 and b0==0 for a,b0 in eqby[:7])and eqby[7][0]>0
 print('rooted tree order counts',list(map(len,grades[1:])),'total',len(ids),'three integer calibrations')
 print('nonidentical terminal rooted profiles and fold losses by order',eqby)
 print('all original individual elementary weights common digest',h.hexdigest())
 # Two branches equal to the seven-vertex tall tree; their primitive values are A^7*1.
 old=raw[0];sb=[]
 for kk,(_,bb)in enumerate(tabs):sb.append(sum(b0*vv**2 for b0,vv in zip(bb,kernels[kk][tall7])))
 for a,v in zip(aa,sb):assert v-sb[0]==b[s]*(a-1)*delta**2
 print('explicit order-fifteen two-tall witness, grade-seven terminal difference',delta,'changes',[v-sb[0]for v in sb])
if __name__=='__main__':run()
