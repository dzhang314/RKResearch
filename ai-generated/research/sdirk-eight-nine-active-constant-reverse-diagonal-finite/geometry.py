"""Original Q(v)[g,s,u] input equations and the leading homogeneous bounds."""
from flint import fmpq as Rat,fmpq_mpoly_ctx,nmod_mpoly_ctx,nmod_poly
from itertools import combinations,product
from functools import lru_cache
from math import gcd,lcm,prod
C=fmpq_mpoly_ctx.get(('u','g','s','v'));u,g,s,v=C.gens();one=C.constant(1);zero=one-1;rel=v*v-Rat(1,2);L=[1,-20,90,-140,70];M=[-1,12,-30,20]
def can(z):return z%rel
def hor(q,z):
 x=zero
 for a in q[::-1]:x=can(x*z+a)
 return x
def conj(z):return C.from_dict({k:(a if not k[-1] else -a) for k,a in z.to_dict().items()})
def div(z,b):
 z,b=can(z),can(b);bc=conj(b);bb=can(b*bc);q,w=divmod(can(z*bc),bb);assert not w and can(q*b)==z;return q
def mutate(z):return C.from_dict({(i,0,0,k):w for (i,j,l,k),w in z.to_dict().items() if not (j or l)})
def lc(P,idx):
 dd=P.to_dict();e=P.degrees()[idx];return C.from_dict({tuple(0 if j==idx else h for j,h in enumerate(m)):q for m,q in dd.items() if m[idx]==e})
def primitive(z):
 dd=z.to_dict();den=lcm(*(int(i.q) for i in dd.values()));nn=[int(w.p)*(den//int(w.q)) for w in dd.values()];cc=gcd(*nn);return (z*den)/cc
@lru_cache(None)
def source(fr,re):
 A=2+2*v;B=2-2*v if fr else 3+4*v;m=zero if fr else (1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;X=1-g;za=can(g*A);zb=can(g*B);zs=g*s;la,lb,ma,mb=hor(L,za),hor(L,zb),hor(M,za),hor(M,zb);V=can((B-A)*la*lb);ea=can(ha*lb);eb=can(hb*la);fa=can(ma*lb);fb=can(mb*la);Z0=lambda y:can(ea*(B-y)+eb*(y-A));Z1=lambda y:can(fa*(B-y)+fb*(y-A));B0=lambda X:can(ea*(g*B-X)+eb*(X-g*A));B1=lambda X:can(fa*(g*B-X)+fb*(X-g*A))
 H4=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);gsL=hor(L,zs);Den=div(can(V*hor(M,zs)-Z1(s)*gsL),can((s-A)*(s-B)));Num=div(can(V*H4-Z0(s)*gsL),can((s-A)*(s-B)));sl=can((eb-ea)*Den-(fb-fa)*Num)
 hden=can(g*V*Den)
 def raw(X):
  l=hor(L,X);return can(B0(X)*l*Den+Num*can(g*V*hor(M,X)-B1(X)*l))
 k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;c=X-g*u;d=X-g*(2-u if re else 2*u);hx,hc,hd=map(raw,(X,c,d));T=div(can((2-u)*hc-u*hd+2*(u-1)*k*hx),u*(u-1)*(u-2)) if re else div(can(H*hd+2*J*hc-k*J*hx),u*u)
 sites=[za,zb,zs,X,c,d]; r8=k if re else -k*J; n8=one if re else H; FF=[]
 for second in (False,True):
  cx=d if second else c;rc=r8 if second else k;nc=n8 if second else one;hh=hd if second else hc;tt=can(rc*(X-cx)*hden);rr=[can(tt*ha),can(tt*hb),can(tt*H4),one,k,r8];pp=[can((z-cx)*rc*hx+(X-z)*nc*hh) for z in sites[:3]]+[one,one,n8];f=zero
  for i,z in enumerate(sites):
   js=[j for j in range(6) if j!=i];term=can((-1)**i*hor(L,z)*pp[i])
   for j in js:term=can(term*rr[j])
   for a,b in combinations(js,2):term=can(term*(sites[b]-sites[a]))
   f+=term
  cuts=[(k,4),(Den,2),(s-A,1),(s-B,1),(zs-X,1),(cx-za,1),(cx-zb,1),(cx-zs,1)]
  if re:cuts+=([(u,1),(d-X,4),(d-c,1)] if second else [(u,4),(d-X,1),(d-c,1)])
  else:cuts+=[(u,6)]+([(J,3)] if second else [])
  for b,n in cuts:
   for _ in range(n):f=div(f,b)
  FF.append(primitive(f))
 T=primitive(T);Den=primitive(Den);Num=primitive(Num);sl=primitive(sl)
 gr=(2,3,5,6) if re else (6,3,8,6);assert all((q.degrees()[0],q.degrees()[2])==d for q,d in zip((T,FF[0],FF[1]),((gr[0],gr[1]),(gr[2],gr[3]),(gr[2],gr[3]))))
 print('raw exact grades',fr,re,*[q.degrees() for q in [T]+FF+[Den,Num,sl]],flush=True)
 if not re:
  for z in (T,)+tuple(FF):div(lc(z,0),sl)
 return T,*FF,Den,Num,sl
