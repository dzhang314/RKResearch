"""Independent early-stage tap and four-ordinary-peg interpolation at actual arithmetic fifth graph points."""
from actual import *
from flint import nmod
def direct(p=3001,ntr=27):
 rr=int(sqrt_mod(2,p));P=lambda a:M(a,p);N=lambda a:nmod(a,p);x=P([0,1]);Q,S,T,W,terminal,cguard,graph,fl,fc,hn,hs,Jg,An,Bn=actual()
 def raw(z,v):
  d={};dd=z.degrees()[:4]
  for (i,j,k,m,a),q in z.to_dict().items():
   h=i,j,k,m;d[h]=(d.get(h,0)+int(q.p)*pow(int(q.q),-1,p)*pow(v,a,p))%p
  return dd,tuple(d.items())
 def value(data,ix,y,s,t):
  dg,ar=data;res=[0]*(dg[ix]+1);cs=[None if i==ix else [pow(n,k,p) for k in range(z+1)] for i,(n,z) in enumerate(zip((0,y,s,t),dg))]
  for mm,a in ar:
   for j in range(4):
    if j!=ix:a*=cs[j][mm[j]]
   res[mm[ix]]+=a
  return P([r%p for r in res])
 def ip(ns,vs):
  z=P([]);w=P([1]);
  for j,a in zip(ns,vs):z+=w*(a-z(j))/w(j);w*=x-j
  return z
 def ex(z,q):w,r=divmod(z,q);assert r.is_zero();return w
 for v in (rr,p-rr):
  qraw=raw(Q,v);tabs=[raw(z,v) for z in (hn,hs,Jg,fc,fl,S,T,W)];V=N(v);A=2+V;B=3+2*V;m=(1+3*V)/2;ha=(A-1)/2;hb=(B-1-m)/2;D=-N(4)/3+2*(A+B)-2*A*B;H=(A*B+(-A-B-A*B)*x+(1+(A+B)/2)*x*x-x**3/3)/D
  eA=ip((A,B),(1,(hb+m*ha)/hb));eT=ip((A,B),((A**3+A-1-A**4/4)/ha,(B**3+B-1-m+m*A**3-B**4/4)/hb));nr=0
  for nn in range(3,p):
   z=nn;s=N(nn);tt=(11*nn+23)%p;t=N(tt);U=t+1;h4=H(s)
   if h4==0 or U==0 or len(set(map(int,(A,B,s,t))))<4:continue
   C=x**3-3*U*x*x/2+3*U*U*x/5-U**3/20;L=x**4-2*U*x**3+9*U*U*x*x/7-2*U**3*x/7+U**4/70;eL=ip((A,B),(L(A)/ha,L(B)/hb));D4=L(s)-eL(s)*h4
   if D4==0:continue
   a=(B*(s-1-2*h4)-(s*s/2-s-2*h4))/(B-A);b=s-1-2*h4-a;RA=h4+a*ha+b*hb-eA(s)*h4;RT=2*h4+s**3-s**4/4+a*A**3+b*B**3-eT(s)*h4
   for Y,_ in value(qraw,1,0,nn,tt).roots():
    if Y in (A,B,s,t):continue
    vv=[value(q,0,int(Y),nn,tt) for q in tabs];hN,Hs,j,fc0,fl0=[u[0] for u in vv[:5]]
    if j==0 or hN==0 or fc0==0 or fl0==0 or Hs!=h4:continue
    h5=hN/j;ws=(Y-1-2*h5,Y*Y/2-Y-2*h5,Y**3/3-Y*Y-4*h5/3);aa,bb,cc=[(ws[2]-(i+k)*ws[1]+i*k*ws[0])/((g-i)*(g-k)) for g,i,k in ((A,B,s),(B,s,A),(s,A,B))];assert D4*(h5+aa*ha+bb*hb+cc*h4-eA(Y)*h5)==RA*(L(Y)-eL(Y)*h5);assert D4*(2*h5+Y**3-Y**4/4+aa*A**3+bb*B**3+cc*s**3-eT(Y)*h5)==RT*(L(Y)-eL(Y)*h5)
    ns=[A,B,s,Y];hh=[ha,hb,h4,h5];q=fl0*C-fc0*L;T0=ip(ns[:3],[q(j)/h for j,h in zip(ns,hh)]);assert q(Y)==h5*T0(Y);rn=q(t);tn=T0(t)
    if T0.degree()!=2 or tn==0 or rn==0 or q.gcd(T0)!=1 or any(q(j)==0 for j in ns):continue
    pp=ip(ns,[h4*hN*L(j)/h for j,h in zip(ns,hh)]);bb=P([1]);
    for j in ns:bb*=x-j
    j1,jr=divmod(T0*pp,bb);pc=ex(q*pp-T0*h4*hN*L,bb)/fl0;ww=ex(T0*T0*h4*hN*L+q*ip(ns,[-T0(j)**2*h4*hN*L(j)/q(j) for j in ns]),bb);assert ww==j1*q-fl0*T0*pc
    assert vv[5:]==[q,T0,ww]
    for ug,_ in M([2,-1,-4,1],p).roots():
     ug=N(int(ug));gap=2*q(t-ug)*T0(t)-(1+2*ug-ug*ug)*q(t)*T0(t-ug)
     assert vv[7](t-ug)==ww(t-ug) and gap==2*vv[5](t-ug)*vv[6](t)-(1+2*ug-ug*ug)*vv[5](t)*vv[6](t-ug)
    nr+=1
    if nr==ntr:break
   if nr==ntr:break
  assert nr==ntr;print('actual reconstructed fifth taps, four ordinary pegs, true terminal/penultimate and all actual split-gap amplitudes',p,v,nr,len(M([2,-1,-4,1],p).roots()),flush=True)
if __name__=='__main__':
 for p in (1129,65521):direct(p,49)
