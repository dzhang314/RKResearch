from flint import fmpq_mpoly_ctx as Ctx,fmpq_poly as Q,fmpq as Rat
from math import comb,factorial
def determinant(a,C):
 a=[r[:] for r in a];d=C.constant(1);sign=1;n=len(a)
 for k in range(n-1):
  ix=next((i for i in range(k,n)if a[i][k]),None)
  if ix is None:return C.constant(0)
  if ix!=k:sign=-sign;a[ix],a[k]=a[k],a[ix]
  s=a[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    a[i][j]=(a[i][j]*s-a[i][k]*a[k][j])//d
  d=s
 return a[-1][-1]*sign

import json,sys
from pathlib import Path
C=Ctx.get(('q','m','z'));q,m,z=C.gens();Z=C.constant(0);I=C.constant(1)
D=sum((c*q**i for i,c in enumerate([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543])),Z)
red=lambda a:a%D
def main():
 T=7*q+2;t=2*q;b=1+m;L=(4+b)*t-4*b;e0=L;e1=b*L;e2=(1+2*t-t**2)*L+4*t*(t**2-2*t+m)
 f0=((4+b)*z-4*b)*(e2-L*(1+2*z-z*z))-4*L*z*(z*z-2*z+m)
 assert red((5*t-4)+(t-4)*(2*t-t*t)).gcd(D).is_constant() and red(q*(q-1)).gcd(D).is_constant()
 F=f0//((z-t)*b);assert f0==F*(z-t)*b and F.degrees()[1:]==(1,2)
 B=F.subs({'m':0});A=F.subs({'m':1})-B;Res=red(A.resultant(B,'z'));assert Res and Res.gcd(D).is_constant()
 print('F',F,'gcd shape coefficient resultant / D unit',flush=True)
 rr=[[I,Z],[Z,I]]
 for j in range(3):rr.append([2*v-m*w for w,v in zip(rr[-2],rr[-1])])
 def row(j):return [I if j==0 else Z,*rr[j],t**j,z**j,(3*q)**j,Z]
 M=[row(j)for j in range(5)]
 for i in (0,1):
  r=row(i);M.append([r[0]*e0,r[1]*e1,r[2]*e1,r[3]*e2,r[4]*e2,Z,r[5]])
 def mu(k):return red(sum(((-1)**(k-i+4-l)*comb(k,i)*comb(4,l)*Rat(factorial(i),factorial(i+l+1))*T**(i+l)for i in range(k+1)for l in range(5)),Z))
 rhs=[mu(i)for i in range(5)]+[Z,Z];w=[red(determinant([[rhs[i]if j==k else t for j,t in enumerate(r)] for i,r in enumerate(M)],C))for k in range(7)]
 H=red(w[6]**2+w[5]*(w[0]*e0**2+w[1]*e1**2+(w[3]+w[4])*e2**2));dh=H.degrees()[1];print('raw original Q(q)-coefficient degrees m,z',H.degrees()[1:],'terms',len(H),flush=True)
 def sub(f):
  d=f.degrees()[1];V=f
  S=Z
  for i in range(d+1):
   W=Z
   for (k,j,l),c in f.to_dict().items():
    if j==i:W+=c*q**k*z**l
   S=red(S+red(W*red((-B)**i)*red(A**(d-i))))
  return S
 assert H.degrees()[1:]==(10,8)
 S=sub(H);assert S.degrees()[2]==26;print('S degree',S.degrees(),'terms',len(S),flush=True)
 def norm(Y):
  NN=D.resultant(Y,'q');r=Q([NN.to_dict().get((0,0,i),0)for i in range(NN.degrees()[2]+1)]);return r.numer()//r.numer().content()
 def Kpoly(Y):
  a=[]
  for i in range(Y.degrees()[2]+1):
   t={}
   for (k,j,l),v in Y.to_dict().items():
    if l==i:t[k]=v
   a.append(Q([t.get(j,0)for j in range(max(t.keys(),default=0)+1)]))
  return a
 kd=Kpoly(D)[0];
 def gr(a,b):
  def trim(a):
   while a and not a[-1]:a.pop()
   return a
  while b:
   d,iv,_=b[-1].xgcd(kd);assert d==Q([1]);c=[(x*iv)%kd for x in b]
   while len(a)>=len(c):
    w=a[-1];dd=len(a)-len(c)
    for i,y in enumerate(c):a[i+dd]=(a[i+dd]-w*y)%kd
    trim(a)
   a,b=c,a
  return a
 # Saturate only physical, known units/inequalities; removing their factors at a root would violate a physical guard.
 Gs={'A':A,'m':B,'beta':A-B,'Y2on':(t*t-2*t)*A-B,'lc':red((5*t-4)*A-(t-4)*B),'z=2q':z-t,'z=3q':z-3*q,'h1double':A+B,'Y2off':sub(e2-L*(1+2*z-z*z))}
 cur=Kpoly(S);regular=[]
 for n,poly in Gs.items():
  h=Kpoly(poly);g=gr(cur[:],h[:]);e=[]
  while len(g)>1:
   e.append(len(g)-1);rem=cur[:];quo=[Q([])]*(len(rem)-len(g)+1)
   while len(rem)>=len(g):
    t0=len(rem)-len(g);w0=(rem[-1]*g[-1].xgcd(kd)[1])%kd;quo[t0]=w0
    for i,c0 in enumerate(g):rem[t0+i]=(rem[t0+i]-w0*c0)%kd
    while rem and not rem[-1]:rem.pop()
   assert not rem;cur=quo;g=gr(cur[:],h[:])
  print(n,'removed degrees',e,'remaining deg',len(cur)-1,flush=True)
 Sred=sum((c*q**j*z**i for i,t0 in enumerate(cur)for j,c in enumerate(t0)),Z)
 assert len(cur)==10
 # Preserve every genuinely singular constraint from alternate row omissions.
 r=row(2);MM=M+[[r[0]*e0,r[1]*e1,r[2]*e1,r[3]*e2,r[4]*e2,Z,r[5]]];RR=rhs+[Z]
 aug=red(determinant([rr0+[y0]for rr0,y0 in zip(MM,RR)],C))
 print('all linear rows augmented',len(gr(cur[:],Kpoly(sub(aug))))-1 if aug else 'identically zero',flush=True)
 for omit in range(8):
  get=[j for j in range(8)if j!=omit];K=[MM[j]for j in get];rR=[RR[j]for j in get]
  dt=red(determinant(K,C));old=gr(cur[:],Kpoly(sub(dt))) if dt else cur
  ws=[red(determinant([[rR[i]if j==k else tt0 for j,tt0 in enumerate(rr0)]for i,rr0 in enumerate(K)],C))for k in range(7)]
  SS=red(ws[6]**2+ws[5]*(ws[0]*e0**2+ws[1]*e1**2+(ws[3]+ws[4])*e2**2))
  if SS:cur=gr(cur[:],Kpoly(sub(SS)))
  if ws[5]and dt:
   sh=gr(cur[:],Kpoly(sub(ws[5]))); d0=gr(sh[:],Kpoly(sub(dt)))
   print('omit',omit,'rank drop',len(old)-1,'square leaves',len(cur)-1,'zero pivotal weight',len(sh)-1,'both',len(d0)-1,flush=True)
 assert len(cur)==6
 # For a physical linear system, every Cramer numerator vanishes when a chosen square matrix is singular.
 dt=red(determinant(M,C));cf=gr(cur[:],Kpoly(sub(dt)));nf=gr(cf[:],Kpoly(sub(w[5])));assert len(nf)==1
 if len(cf)>1:
  rem=cur[:];out=[Q([])]*(len(rem)-len(cf)+1)
  while len(rem)>=len(cf):
   i=len(rem)-len(cf);k0=(rem[-1]*cf[-1].xgcd(kd)[1])%kd;out[i]=k0
   for j,x0 in enumerate(cf):rem[i+j]=(rem[i+j]-k0*x0)%kd
   while rem and not rem[-1]:rem.pop()
  assert not rem;cur=out
 print('excluded inconsistent singular original rank degrees',len(cf)-1,'remaining',len(cur)-1)
 Sred=sum((c*q**j*z**i for i,t0 in enumerate(cur)for j,c in enumerate(t0)),Z)
 print('norm of safe remainder',flush=True);NN=norm(Sred);print('norm degree',NN.degree(),'factor degrees',[(t.degree(),e)for t,e in NN.factor()[1]],flush=True)
 assert cur[-1].gcd(kd).degree()==0 and len(cf)==3 and len(cur)==4 and NN.degree()==24 and [(t.degree(),e)for t,e in NN.factor()[1]]==[(24,1)]
 def enc(a):return [[str(v)for v in t0]for t0 in Kpoly(a)]
 data={'D':[int(x)for x in kd],'norm':[int(x)for x in NN],'shape_m':enc(A),'shape_const':enc(B),'cubic':enc(Sred)}
 output=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n';dest=Path(__file__).with_name('candidate-data.json')
 if '--emit' in sys.argv:dest.write_text(output)
 else:assert dest.read_text()==output
 return F,H,Sred,NN
if __name__=='__main__':main()
