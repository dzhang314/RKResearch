from projection import *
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
def original_field():
 U,A,B,guard,mu,bad,(fc,rn,rd,d,J,H,k)=getdata(False);zm=scalar_monic(pair(mu));q=zm[0]*zm[0]-zm[1]*zm[1]/2;q=q/q.leading_coefficient()
 ff=q.factor()[1];assert len(ff)==1 and ff[0][0].degree()==72 and ff[0][1]==1
 FF=F(q);vv=FF.red(-zm[0]*FF.inv(zm[1]));assert 2*FF.red(vv*vv)==1
 def uco(t):
  return [FF.red(h0+vv*h1) for j in range(t.degrees()[3]+1) for h0,h1 in [pair(co(t,3,j))]]
 uf,af,bf=map(uco,(U,A,bad));line=FF.gcd(uf,bf);assert len(line)==2
 ev=lambda t:FF.rem(uco(t),line)
 assert all(not ev(t) for t in (U,bad,sub(rn,0,d),A));assert all(ev(t) for t in (rd,fc,J,H,k))
 print('irreducible rational norm, genuine v and monic gap',q.degree(),len(line)-1,flush=True)
 print('original line divides U, A and L(d); its Cramer specialization has zero Gauss RHS and nonzero denominators',flush=True)
 return q,vv,line,U,A,bad
def certify_entire_gcd(data):
 from transfer import cvz,cvp,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
 q,vv,line,U,A,bad=data
 for p,vs in ((30119,(4375,25744)),(30137,(8208,21929))):
  Nr,Vr,lr=(cvp(t,p) for t in (q,vv,line[0]))
  assert Nr.degree()==72 and Nr.gcd(Nr.derivative()).degree()==0
  for z in vs:
   mu=Nr.gcd(Vr-z);assert mu.degree()==36
   U0,A0,Z0=(cvz(f,p,z) for f in (U,A,bad));count=0;rows=[]
   for fi,n in mu.factor()[1]:
    e=fi.degree();assert n==1;E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fi.coeffs()))));R=fq_default_poly_ctx(E);G=E.gen() if e>1 else E(-int(fi[0]));T=R.gen()
    map0=lambda a:sum((int(c)*G**j*T**h for (j,h),c in a.to_dict().items()),T*0)
    f,a,b=map(map0,(U0,A0,Z0));dd=T+sum((int(c)*G**i for i,c in enumerate((lr%fi).coeffs())),E.zero());assert f.degree()==5 and b.degree()==4 and f.gcd(b)==dd and (a%dd).is_zero()
    cofactor,rr=divmod(f,dd);assert rr.is_zero() and cofactor.degree()==4 and cofactor.gcd(a)==R.one()
    assert f.gcd(dd**5).degree()==1;count+=e;rows.append(e)
   assert count==36;print('original U divided by genuine linear gap coprime to actual A: full unit-leading sections',p,z,sorted(rows),flush=True)
 print('exact gcd of original U and actual A is the unique line dividing L(d) in the degree-72 rational field',flush=True)
if __name__=='__main__':certify_entire_gcd(original_field())
