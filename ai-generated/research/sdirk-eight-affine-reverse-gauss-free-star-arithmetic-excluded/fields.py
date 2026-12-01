from original import *
class F:
 def __init__(self,h):self.h=h;self.o=fmpq_poly([1]);self.z=fmpq_poly([])
 def inv(self,a):
  k,u,_=a.xgcd(self.h);assert k==1;return u
 def red(self,a):return a%self.h
 def clean(self,a):
  a=list(a)
  while a and not a[-1]:a.pop()
  return a
 def mon(self,a):
  a=self.clean(a)
  if not a:return []
  sc=self.inv(a[-1]);return [self.red(sc*b) for b in a]
 def rem(self,a,b):
  n=len(b);assert n and b[-1]==1;a=self.clean(a)
  while len(a)>=n:
   w=a[-1];q=len(a)-n
   for j in range(n-1):a[q+j]=self.red(a[q+j]-w*b[j])
   a.pop();a=self.clean(a)
  return a
 def gcd(self,a,b):
  a,b=self.mon(a),self.mon(b)
  while b:a,b=b,self.mon(self.rem(a,b))
  return a
def special(br):
 U,a,b,Q,coef,L,objs,uni,div=go(br);J,H,k,x,c,d,mc,uc,D4,Fc,E=objs
 _,_,groups=projected(br)
 for nm,gg in groups:
  for q0,n in gg.factor()[1]:
   q=q0/q0.leading_coefficient();FF=F(q);un=lambda z: [FF.red(uni(coef(z,3,j))) for j in range(z.degrees()[3]+1)]
   before=FF.gcd(un(U),un(a));print('actual original fourth cut gap',br,nm,q.degree(),len(before)-1,flush=True)
   tgt=J if nm=='r8=0' else L(d);bad=FF.rem(un(tgt),before)
   assert len(before)==2 and not bad;print('all true common gaps satisfy',br,nm,q.degree(),len(before)-1,flush=True)
if __name__=='__main__':
 for h in (0,1):special(h)
