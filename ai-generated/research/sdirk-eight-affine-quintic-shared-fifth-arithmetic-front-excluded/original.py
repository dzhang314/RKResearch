from flint import fmpq_mpoly_ctx, fmpq as Q
from functools import lru_cache
R=fmpq_mpoly_ctx.get(('g','s','y','v'));g,s,y,v=R.gens();o=R.constant(1);z=o-1;jv=v*v-Q(1,2);jy=y**3-9*y*y+18*y-6
def cf(f,i,n):return R.from_dict({tuple(0 if j==i else e for j,e in enumerate(k)):a for k,a in f.to_dict().items() if k[i]==n})
def sub(f,i,t):return sum((cf(f,i,n)*t**n for n in range(f.degrees()[i]+1)),z)
def quo(a,b):h,rm=divmod(a,b);assert not rm;return h
@lru_cache(None)
def orig(cubic,star=True):
 A=2+2*v;B=2-2*v if star else 3+4*v;m=z if star else (1+6*v)/2;a=(A-1)/2;b=(B-1-m)/2;can=lambda q:q%jv
 def div(a0,b0):
  a0=can(a0);b0=can(b0);bc=cf(b0,3,0)-v*cf(b0,3,1);return can(quo(can(a0*bc),can(b0*bc)))
 be=g*y
 L=lambda t:can((1+t*(-20+t*(90+t*(-140+70*t))))/70);l1=lambda t:t-Q(1,2);l2=lambda t:can(t*t-t+Q(1,6));l3=lambda t:can(t**3-Q(3,2)*t*t+Q(3,5)*t-Q(1,20));K=lambda t:can(1+12*l1(t)*l1(be)+180*l2(t)*l2(be)+2800*l3(t)*l3(be))
 la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);cl=can(a*kb-b*ka);ck=can(b*la-a*lb);D=can(la*kb-lb*ka);C=lambda t:can(cl*L(t)+ck*K(t));SS=can((s-A)*(s-B))
 h=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-Q(4,3)+2*(A+B)-2*A*B)
 q=div(B*(s-1-2*h)-(s*s/2-s-2*h),B-A);qb=can(s-1-2*h-q);t4=can(s**3-s**4/4+2*h+A**3*q+B**3*qb);al4=can(h+a*q+b*qb)
 ta=can(A**3-A**4/4+2*a);tb=can(B**3-B**4/4+2*b+m*A**3)
 rr=lambda Z,za,zb:div(a*b*(B-A)*Z-h*(b*(B-s)*za+a*(s-A)*zb),SS)
 dl,dt,dh=(rr(L(g*s),la,lb),rr(t4,ta,tb),rr(al4,a,b+m*a));E=div(C(g*s)-D*h,SS*g)
 # Interpolate true row-five donor values as quadratics at A,B,s; true fifth h is zero.
 E3=lambda x:can((x-A)*(x-B)*(x-s));F=[y-1,y*y/2-y,y**3/3-y*y];pow3=[can(A*B*s),can(-A*B-A*s-B*s),can(A+B+s)]
 tc=can(y**3-y**4/4+sum((f*p for f,p in zip(F,pow3)),z))
 # h4 agrees with a,b by exact chronology, and matches its actual fourth at s.
 assert can(sub(h,1,A)-a)==z and can(sub(h,1,B)-b)==z
 hc=can(sum((w*cf(h,1,i) for i,w in enumerate(F)),z)+cf(h,1,3)*sum((f*p for f,p in zip(F,pow3)),z))
 M=can(dt*hc-dh*tc);T=can(dl*tc-dt*L(be));W=can(dl*hc-dh*L(be));shape=div(M,jy*(3*s-2*y-1)) if star else M
 if star:assert shape.degrees()[:3]==(0,0,0) and shape and dt.degrees()[:3]==(0,0,0) and dt
 if not star:
  def solve(rows):
   mat=[list(z) for z in rows];n=len(mat)
   for j in range(n):
    k=next(i for i in range(j,n) if mat[i][j]);mat[k],mat[j]=mat[j],mat[k];mat[j]=[div(t,mat[j][j]) for t in mat[j]]
    for i in range(n):
     if i!=j:mat[i]=[can(aa-mat[i][j]*bb) for aa,bb in zip(mat[i],mat[j])]
   return [row[-1] for row in mat]
  trans=solve([[cf(z,1,i) for z in (dt,s*dt,dh,s*dh)]+[o if i==0 else z] for i in range(4)]);P,Q0=trans[0]+s*trans[1],trans[2]+s*trans[3];assert can(P*dt+Q0*dh)==o;F=can(P*T+Q0*W)
  return E,M,F,T,W,cl,ck,D,L(be),C(be)
@lru_cache(None)
def projections():
 E,M,F,*_=orig(False,False);can=lambda t:t%jv
 print('original arithmetic fifth initial',E.degrees(),M.degrees(),F.degrees(),flush=True);a=can(E.resultant(F,0));print('original arithmetic fifth gamma resultant',a.degrees(),flush=True)
 fullY=can(a.resultant(M,1));print('original arithmetic fifth Y resultant',fullY.degrees(),flush=True)
 A=2+2*v;B=3+4*v;J=can(y**3-(3+3*(A+B)/2)*y*y+3*(A+B+A*B)*y-3*A*B)
 def div_field(z,t):
  t=can(t);h=cf(t,3,0)-v*cf(t,3,1);q=quo(can(z*h),can(t*h));assert can(q*t)==z;return q
 rem=div_field(fullY,can(J**36));assert rem.degrees()==(0,0,149,1)
 def red_j(z):
  # v first, then monic J in y over Q(v). A degree below 3 in y is the unique remainder.
  z=can(z)
  while z and z.degrees()[2]>=3:
   n=z.degrees()[2];q=cf(z,2,n);z=can(z-q*y**(n-3)*J)
  return z
 Ms=red_j(M);assert Ms.degrees()[1]==2
 # Exact specialization y satisfying J, then the original physical s-y factor.
 Mlin=cf(Ms,1,2)*s+cf(Ms,1,1)+cf(Ms,1,2)*y;assert red_j(Ms-(s-y)*Mlin)==0 and Mlin.degrees()[1]==1
 print('original arithmetic fifth exceptional cubic exponent and generic degree',36,rem.degrees()[2],flush=True);print('original arithmetic fifth exceptional fourth before/after paid gap',Ms.degrees()[1],Mlin.degrees()[1],flush=True)
 return a,rem,J,Mlin
if __name__=='__main__':projections()
