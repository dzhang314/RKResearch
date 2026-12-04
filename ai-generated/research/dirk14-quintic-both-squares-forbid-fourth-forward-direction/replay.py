from fractions import Fraction as F
from math import prod
def test_overlap():
 # An exact, intentionally overlapping test of the residue and cross-term part.
 # The arbitrary measured weights in this separate test are NOT claimed to have scalar order 13.
 rough=list(map(F,range(1,15)));virt=list(map(F,range(21,26)));meas=list(map(F,(2,3,17,19)));wm=list(map(F,(5,7,11,13)));ss=meas+virt;t=F(-1);kappa=F(1)
 hull=lambda u,ns:prod(u-z for z in ns)
 dh=lambda u,ns:hull(u,[z for z in ns if z!=u])
 val=lambda a,h,u:sum(v*hull(u,[z for z in a if z!=x])/dh(x,a)for x,v in zip(a,h))
 pm=lambda x:hull(x,virt);Q=lambda x:(x-t)**2
 wr=[kappa*Q(x)**2/(pm(x)*dh(x,rough))for x in rough];wv=[-kappa*Q(x)**2/(dh(x,virt)*hull(x,rough))for x in virt];ww=wm+wv;ds=[1/(w*dh(x,ss))for x,w in zip(ss,ww)]
 Lvals=[(x-t)*d for x,d in zip(virt,ds[4:])];p2=lambda x:x*x-3*x+2;fc=[pm(x)/(x-t)*p2(x)for x in rough]+[F(0)]*4
 # Physical rough and measured arrays deliberately retain both masses at 2 and 3.
 star=[val(virt,Lvals,x)/(x-t)for x in rough]+ds[:4];v=[3*a+b for a,b in zip(star,fc)];W=wr+wm;C=rough+meas
 assert len(C)==18 and len(set(C))==16
 for k in (0,1):
  pair=lambda u,v:sum(w*x**k*a*b for x,w,a,b in zip(C,W,u,v))
  ssum=sum(w*x**k*u*u for x,w,u in zip(ss,ww,ds))
  assert pair(star,fc)==pair(fc,fc)==0 and pair(star,star)==ssum and pair(v,v)==9*ssum
 print('exact scalar/physical residue transfer and both cross-term cancellations with two rough-measured collisions: passed')
 # Strict positivity on a nonzero real polynomial of degree at most six,
 # independently from the integral argument, via exact rational positive LDL pivots.
 a=[[1/F(i+j+2)for j in range(7)]for i in range(7)];piv=[]
 for k in range(7):
  h=a[k][k];assert h>0;piv.append(h)
  for i in range(k+1,7):
   for j in range(k+1,7):a[i][j]-=a[i][k]*a[k][j]/h
 print('shifted Hilbert rational LDL pivots',*[str(x)for x in piv])
def exact_branch():
 from parent13 import full,check,nz,dot,P,hull,Z
 h=full();c,b,f,v=map(h.get,('c','b','f','v'));d=h['d'];pm=P(d['pc']);corr=P(d['corr']);lc=d['pc'][-1];p2=[a*corr(x) for a,x in zip(f,c)];can=[lc*(u+w)for u,w in zip(v,p2)]
 # Hidden arbitrary; b is zero there. Physical normalized v = v_*/lc - f corr.
 ss=h['nm'][1:]+h['vs'];ww=h['W'][1:];D=P(hull(ss));dv=[1/(w*D.derivative()(x))for x,w in zip(ss,ww)]
 check([sum((w*x**j*t for x,w,t in zip(ss,ww,dv)),Z)for j in range(8)],'1e-95')
 for k in (0,1):
  pair=lambda a,z:dot(b,[t**k*i*j for t,i,j in zip(c,a,z)])
  sq=pair(can,can);trans=sum((w*x**k*t*t for x,w,t in zip(ss,ww,dv)),Z)
  check([pair(can,p2),pair(p2,p2),sq-trans,lc*lc*pair(v,v)-sq],'1e-78')
  if not k:check([sq,trans],'1e-78')
  else:nz(sq);nz(trans)
  print('clock degree',k,'canonical physical square',sq.str(13),'nine-node square',trans.str(13),'physical subtracted square',pair(v,v).str(13))
if __name__=='__main__':test_overlap();exact_branch()
