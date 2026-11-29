from flint import nmod_poly
from itertools import product
def run(p):
 P=lambda x:nmod_poly(x,p);X=P([0,1]);iv=lambda n:pow(int(n)%p,-1,p)
 val=lambda q,x:int(q(int(x)%p))
 r2=(X*X-2).roots();L3=X**3-3*iv(2)*X**2+3*iv(5)*X-iv(20);rs=[int(r) for r,e in L3.roots()]
 if len(r2)!=2 or len(rs)!=3:return
 def ip2(a,b,v,w):return ((b-X)*v+(X-a)*w)*iv(b-a)
 L4=X**4-2*X**3+9*iv(7)*X**2-2*iv(7)*X+iv(70)
 print('p',p,'gauss',rs,flush=True)
 for t2,r0,front in product([int(v) for v,e in r2],rs,('S','A')):
  t=t2*iv(2)%p;A=(2+2*t)%p;B=(2-2*t if front=='S' else 3+4*t)%p;m=(0 if front=='S' else (1+6*t)*iv(2))%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p
  L=ip2(A,B,ha,hb);K= -int(L[0])*iv(L[1])%p;g=r0*iv(K)%p
  H=(A*B-(A+B+A*B)*X+(1+(A+B)*iv(2))*X**2-iv(3)*X**3)*iv(-4*iv(3)+2*(A+B)-2*A*B)
  h4,rem=divmod(H-L,(X-A)*(X-B));assert not rem and h4.degree()==1
  sm= -int(h4[0])*iv(h4[1])%p;rr=[r*iv(g)%p for r in rs if r!=r0]
  svals=[(v,'hole') for v in rr if val(H,v)==0]+[(sm,'ordinary')]
  print(t2,r0,front,'g,K,s*,h4at2holes',g,K,sm,[val(H,v) for v in rr],end=' ')
  for s,kind in svals:
   h=val(H,s);hs=(ha,hb,h);ls=(A,B,s)
   if s in (A,B):print('collided',end='; ');continue
   line=ip2(A,B,val(L4,g*A)*iv(ha),val(L4,g*B)*iv(hb))
   AA=ip2(A,B,1,(hb+m*ha)*iv(hb));TA=ip2(A,B,(A**3+A-1-A**4*iv(4))*iv(ha),(B**3+B-1-m+m*A**3-B**4*iv(4))*iv(hb))
   mu0=s-1-2*h;mu1=s*s*iv(2)-s-2*h
   co=(B*mu0-mu1)*iv(B-A)%p;be=(mu0-co)%p
   D=(val(L4,g*s)-val(line,s)*h)%p;RA=(h+co*ha+be*hb-val(AA,s)*h)%p;RT=(s**3-s**4*iv(4)+2*h+co*A**3+be*B**3-val(TA,s)*h)%p
   def tap(y,hv):
    w0=y-1-2*hv;w1=iv(2)*y*y-y-2*hv;w2=iv(3)*y**3-y*y-4*iv(3)*hv
    c=[(w2-(bb+cc)*w1+bb*cc*w0)*iv((aa-bb)*(aa-cc)) for aa,bb,cc in [(A,B,s),(B,s,A),(s,A,B)]]
    a=hv+sum(z*v for z,v in zip(c,hs))-AA(y)*hv;t=y**3-iv(4)*y**4+2*hv+sum(z*v**3 for z,v in zip(c,ls))-TA(y)*hv;k=L4(g*y)-line(y)*hv
    return D*a-RA*k,D*t-RT*k
   fa,fb=tap(X,L);pa=(X-A)*(X-B)*(X-s)
   aa,ar=divmod(fa,pa);bb,br=divmod(fb,pa);assert not ar and not br
   assert aa.degree()==bb.degree()==1 and aa.gcd(bb)==1 and all(val(H,v)!=0 and int(tap(v,0)[0])%p!=0 for v in rr)
   print('J',aa,bb,'gcd',aa.gcd(bb),'at fifth holes',[((int(f)%p,int(j)%p)) for f,j in [tap(v,0) for v in rr]],end='; ')
  print()
if __name__=='__main__':
 for p in (1129,1783):run(p)
