from geometry import *
@lru_cache(None)
def front(fr):
 y=u;A=2+2*v;B=2-2*v if fr else 3+4*v;m=zero if fr else (1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;la,lb,ma,mb=hor(L,can(g*A)),hor(L,can(g*B)),hor(M,can(g*A)),hor(M,can(g*B));V=can((B-A)*la*lb);Z0=lambda y:can(ha*lb*(B-y)+hb*la*(y-A));Z1=lambda y:can(ma*lb*(B-y)+mb*la*(y-A));hs=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);gsL=hor(L,g*s);D=div(can(V*hor(M,g*s)-Z1(s)*gsL),can((s-A)*(s-B)));N=div(can(V*hs-Z0(s)*gsL),can((s-A)*(s-B)));sl=can((hb*la-ha*lb)*D-(mb*la-ma*lb)*N);hden=can(V*D);raw=can(Z0(y)*hor(L,g*y)*D+N*can(V*hor(M,g*y)-Z1(y)*hor(L,g*y)));delta=can((B-A)*(s-A)*(s-B));tauA=can(A**3-A**4/4+2*ha);tauB=can(B**3-B**4/4+2*hb+m*A**3);alpA=ha;alpB=can(hb+m*ha)
 def mom(z,h,w):
  return [can((z-1)*w-2*h),can((z*z/2-z)*w-2*h),can((z**3/3-z*z)*w-4*h/3)]
 ms=mom(s,hs,one);p=div(can(B*ms[0]-ms[1]),B-A);q=can(ms[0]-p);ts=can(s**3-s**4/4+2*hs+p*A**3+q*B**3);aS=can(hs+p*ha+q*hb);my=mom(y,raw,hden);l=[]
 for j,t in enumerate((A,B,s)):
  o,w=[z for i,z in enumerate((A,B,s)) if i!=j];l.append(can(div(delta,can((t-o)*(t-w)))*can(my[2]-(o+w)*my[1]+o*w*my[0])))
 ty=can(((y**3-y**4/4)*hden+2*raw)*delta+sum((can(z*t**3) for z,t in zip(l,(A,B,s))),zero));ay=can(raw*delta+sum((can(z*h) for z,h in zip(l,(ha,hb,hs))),zero));AB=can(ha*hb*(B-A))
 def rem(z,zz,h,L0,L1):return can(AB*zz-h*can(hb*(B-z)*L0+ha*(z-A)*L1))
 ls=rem(s,gsL,hs,la,lb);ly=rem(y,can(hden*delta*hor(L,g*y)),can(raw*delta),la,lb);ls0=div(ls,can((s-A)*(s-B)));out=[];anchors=[]
 for S,Y,ta,tb in ((ts,ty,tauA,tauB),(aS,ay,alpA,alpB)):
  ss=rem(s,S,hs,ta,tb);anchors.append(primitive(div(ss,can((s-A)*(s-B)))));yy=rem(y,Y,can(raw*delta),ta,tb);f=can(ls*yy-ss*ly)
  for cut in [y-A,y-B,y-s,s-A,s-B,s-A,s-B]:f=div(f,cut)
  f=primitive(f);out.append(f);print('genuine restricted front fifth',fr,f.degrees(),flush=True)
 a0,a1=anchors
 if fr:assert a0.degrees()[2]==a1.degrees()[2]==0 and a0 and a1
 else:
  swap=lambda z:C.from_dict({(k,j,i,t):w for (i,j,k,t),w in z.to_dict().items()});ca,cb=[swap(z) for z in anchors];row=[[coeff(z,0,j) for j in range(3)] for z in (ca,cb)];a,b=row;c01=can(a[1]*b[0]-a[0]*b[1]);c02=can(a[2]*b[0]-a[0]*b[2]);c12=can(a[2]*b[1]-a[1]*b[2]);assert can(c01*c12-c02*c02) and all(q.degrees()[2]==2 for q in anchors)
 return *out,primitive(ls0),D,N,sl
def mod(z,p,vv):
 K=nmod_mpoly_ctx.get(('y','g','s'),p);dd={}
 for (i,j,k,t),c in z.to_dict().items():m=(i,j,k);dd[m]=(dd.get(m,0)+int(c.p)*pow(int(c.q),-1,p)*(vv if t else 1))%p
 return K.from_dict(dd)
def coeff(P,idx,k):
 return C.from_dict({tuple(0 if j==idx else h for j,h in enumerate(m)):w for m,w in P.to_dict().items() if m[idx]==k})
def bezcub(a,b):
 a,b=[[coeff(z,0,j) for j in range(4)] for z in (a,b)];B=[[zero]*3 for i in range(3)]
 for i in range(1,4):
  for j in range(i):
   q=can(a[i]*b[j]-a[j]*b[i])
   for n in range(i-j):B[i-1-n][j+n]+=q
 return can(sum((B[0][j]*can(B[1][(j+1)%3]*B[2][(j+2)%3]-B[1][(j+2)%3]*B[2][(j+1)%3]) for j in range(3)),zero))
def gdata(fr):
 A=2+2*v;B=2-2*v if fr else 3+4*v;H=can(hor(L,can(g*A))*hor(L,can(g*B)));E=can((1-g-g*A)*(1-g-g*B));return H,E
@lru_cache(None)
def rear0(fr,re):
 H,E=gdata(fr);t,f,d,den,num,sl=source(fr,re);t=primitive(div(t,can(g*H)));fc=primitive(div(f,can(E*H**3*g**(7 if re else 9))));fd=primitive(div(d,can(E*H**3*g**(4 if re else 9))));den=primitive(div(den,g*g));sl=primitive(div(sl,can(g*H)))
 print('fully paid rear original grades',fr,re,*[q.degrees() for q in (t,fc,fd,den,num,sl)],flush=True)
 return t,fc,fd,den,num,sl
@lru_cache(None)
def front0(fr):
 aa,bb,h,den,num,sl=front(fr);H,E=gdata(fr);raw=bezcub(aa,bb);b=raw
 for name,z,n in [('genuine nonzero fourth anchor',h,3),('profile denominator',den,2),('quintic slope',sl,2)]:
  for _ in range(n):b=div(b,z)
 dd={}
 for name,z in [('g',g),('LaLb',H)]:
  ee=0
  while True:
   try:q=div(b,z)
   except AssertionError:break
   b=q;ee+=1
  dd[name]=ee
 b=primitive(b);assert b.degrees()[:3]==(0,30,11) and dd=={'g':12,'LaLb':4};print('true strengthened front',fr,raw.degrees(),b.degrees(),dd,flush=True);return b

@lru_cache(None)
def singular(fr):
 den,num=front(fr)[3:5];den=primitive(div(den,g*g));swap=lambda z:C.from_dict({(k,j,i,t):w for (i,j,k,t),w in z.to_dict().items()});raw=primitive(bezcub(swap(den),swap(num)));H,_=gdata(fr);Q=primitive(div(raw,can(g**6*H**3)));assert Q.degrees()[1]==21;print('original free-fourth singular diagonal',fr,Q.degrees(),flush=True);return Q

def sylbound(A,B,idx,weight):
 m,n=A.degrees()[idx],B.degrees()[idx];scores=[]
 for z,size in ((A,n),(B,m)):
  zz=[q.degrees()[weight] if q else -999 for q in [coeff(z,idx,j) for j in range(z.degrees()[idx]+1)]]
  for k in range(size):scores.append([-999]*k+zz+[-999]*(size-1-k))
 # Exact max-weight matching bound for all nonzero terms of the padded determinant.
 d={0:0}
 for rr in scores:
  nd={}
  for mask,n0 in d.items():
   for j,z in enumerate(rr):
    if (mask>>j)&1 or z<0:continue
    i=mask|(1<<j);nd[i]=max(nd.get(i,-999),n0+z)
  d=nd
 return max(d.values())
