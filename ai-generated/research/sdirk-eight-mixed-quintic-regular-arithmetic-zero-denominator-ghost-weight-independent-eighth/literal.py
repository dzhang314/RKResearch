"""Separate quadrature-column interpolation and literal stage-five responses."""
from flint import nmod_poly as N
from functools import reduce
from itertools import combinations
def vectors(p,v,u,g,s,y,trial=False):
 iv=lambda a:pow(int(a)%p,-1,p);P=lambda a:N(a,p);Z=P([0,1]);A=(2+2*v)%p;B=(3+4*v)%p;m=(1+6*v)*iv(2)%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;i2,i3,i4=iv(2),iv(3),iv(4);h=P([A*B,-A-B-A*B,1+(A+B)*i2,-i3])*iv(-4*i3+2*(A+B)-2*A*B);hs=int(h(s));k=(1+2*u-u*u)%p;x=(1-g)%p;c=(x-g*u)%p;cur=(g*y)%p;L=P([iv(70),-2*iv(7),9*iv(7),-2,1]);C=P([-iv(20),3*iv(5),-3*i2,1]);ct=(A,B,s);hv=(ha,hb,hs);head=tuple(g*j%p for j in ct);nodes=(*head,c,x);assert len(set((*nodes,cur)))==6 and all(hv);prod=lambda xs:reduce(lambda x,y:x*y%p,xs,1);vv=lambda xs:prod(y-x for x,y in combinations(xs,2));F4=(*head,x);va=vv(F4);dl=(g*g*(B-A)*(s-A)*(s-B)*hs)%p;assert dl
 def interp(xs,vs):
  fp=P([]);np=P([1]);
  for a,b in zip(xs,vs):fp+=np*((b-int(fp(a)))*iv(np(a))%p);np*=Z-a
  return fp
 LA=interp((A,B),(1,(hb+m*ha)*iv(hb)));LT=interp((A,B),((A**3+A-1-A**4*i4)*iv(ha),(B**3+B-1-m+m*A**3-B**4*i4)*iv(hb)));ms=lambda X,h:(X-1-2*h,X**2*i2-X-2*h,X**3*i3-X**2-4*h*i3);m0,m1,m2=ms(s,hs);a=(B*m0-m1)*iv(B-A)%p;b=(m0-a)%p;assert (a*A*A+b*B*B-m2)%p==0;ra=(hs+a*ha+b*hb-int(LA(s))*hs)*iv((s-A)*(s-B))%p;rt=(s**3-s**4*i4+2*hs+a*A**3+b*B**3-int(LT(s))*hs)*iv((s-A)*(s-B))%p
 def rsp(sh):
  mm=ms(y,sh);ws=[]
  for i,site in enumerate(ct):
   e,f=[j for l,j in enumerate(ct) if l!=i];ws.append((mm[2]-(e+f)*mm[1]+e*f*mm[0])*iv((site-e)*(site-f))%p)
  return (sh+sum(w*h for w,h in zip(ws,hv))-int(LA(y))*sh)%p,(y**3-y**4*i4+2*sh+sum(w*z**3 for w,z in zip(ws,ct))-int(LT(y))*sh)%p
 a,b=rsp(0);cc,dd=rsp(1);jc=(rt*(cc-a)-ra*(dd-b))%p;H5=(ra*b-rt*a)%p;assert trial or (jc and H5)
 D=(int(L(head[2]))-int(interp(ct[:2],[int(L(e))*iv(h) for e,h in zip(head,hv)])(s))*hs)*iv((s-A)*(s-B))%p;line=interp(ct[:2],[int(L(e))*iv(h) for e,h in zip(head,hv)]);eD=D*(cc-a)+ra*int(line(y));tD=D*(dd-b)+rt*int(line(y));Q5=((D*a-ra*int(L(cur)))*tD-(D*b-rt*int(L(cur)))*eD)*iv(D*(y-A)*(y-B)*(y-s))%p if trial else 0
 W=[[] for _ in range(5)];wr=[int(L(e))*vv(nodes)*iv(prod(e-o for o in nodes if o!=e))%p for e in nodes]
 for SX in (Z*L,-L,C):
  FP=interp(head,[dl*int(SX(e))*iv(h) for e,h in zip(head,hv)]);W[0].append(P([int(FP(x)),-int(SX(x))]));W[1].append(P([k*int(FP(c)),-2*int(SX(c))]));W[2].append(P([sum(k*k*a*dl*dl*iv(h)**2*int(SX(e)) for a,h,e in zip(wr,hv,head)),k*k*wr[4]*int(FP(x))+2*k*wr[3]*int(FP(c))]));W[3].append(P([H5*int(FP(cur))-jc*dl*int(SX(cur))]));a,b=[interp(F4,[-va*int(L(e))*dl*dl*int(SX(e))*iv(h)**2 for e,h in zip(head,hv)]+[t]) for t in (0,-va*int(FP(x))*int(L(x)))];W[4].append(P([va*dl*jc*int(FP(cur))*int(L(cur))+H5*int(a(cur)),H5*int((b-a)(cur))]))
 return (W,Q5,H5,jc,D,hs) if trial else W
