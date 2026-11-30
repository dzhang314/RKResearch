import origin as o
C,G,S,U=o.C,o.G,o.S,o.U
def cq(z):return C.from_dict({(i,0,0):a for i,a in enumerate(z.coeffs())})
class E:
 def __init__(self,P):
  self.P=P;self.n=P.degrees()[0];self.z=C.constant(0);self.o=C.constant(1);self.power={0:self.o}
 def rem(self,z):
  z=o.rd(z);e=self.n
  for i in range(z.degrees()[0],e-1,-1):
   a=C.from_dict({(k-e,j,u):v for (k,j,u),v in z.to_dict().items() if k==i})
   if not a.is_zero():z=o.rd(z-a*self.P)
  return z
 def mul(self,a,b):
  if a.is_zero() or b.is_zero():return self.z
  return self.rem(a*b)
 def atdeg(self,q,n):return C.from_dict({(g,0,u):v for (g,s,u),v in q.to_dict().items() if s==n})
 def mod_s(self,q,M):
  assert self.atdeg(M,M.degrees()[1])==self.o;d=M.degrees()[1];q=self.rem(q)
  for e in range(q.degrees()[1],d-1,-1):q-=self.mul(self.atdeg(q,e)*S**(e-d),M)
  return self.rem(q)
def norm_z(E,fa,fb,na,nb):
 rows=[]
 for array,shifts,D in [(fa,nb,na),(fb,na,nb)]:
  co=[tuple(E.atdeg(z,i) for z in array) for i in range(D,-1,-1)]
  for jj in range(shifts):rows.append({i+jj:c for i,c in enumerate(co)})
 zero=(E.z,E.z,E.z);M={0:(E.o,E.z,E.z)}
 def m(a,b):
  return tuple(E.rem(sum((a[j]*b[n-j] for j in range(n+1)),E.z)) for n in range(3))
 for row in rows:
  out={}
  for mask,a in M.items():
   for col,b in row.items():
    if mask&(1<<col):continue
    code=mask|(1<<col);c=m(a,b);sg=(-1)**((mask >> (col+1)).bit_count());out[code]=tuple(x+sg*y for x,y in zip(out.get(code,zero),c))
  M={k:v for k,v in out.items() if any(not q.is_zero() for q in v)}
 return next(iter(M.values()),zero)
def original():
 cuts,(T19,A9,cross),rs,ex=o.data()
 # T19: justify the real source-bound r-rho quotient in the original etale algebra.
 At=E(T19);ca,cb=list(map(At.rem,ex[0]));rmap=lambda E,z:[E.rem(v) for v in z]
 for z in rs:
  a,b,c=rmap(At,z);assert At.rem(cb**2*a-ca*cb*b+ca**2*c).is_zero()
 q=At.rem(cb**2*ex[1][0]-ca*cb*ex[1][1]+ca**2*ex[1][2]);assert q.is_zero()
 print('original T19: affine C/E common center, four entire tap/ordinal rows vanish identically in s at rho',flush=True)
 # A9: original fixed fourth resultant of H,L vanishes through z^2 for r=(z-l0)/l1.
 Ea=E(A9);l0,l1=rmap(Ea,ex[5]);evalx=lambda z:Ea.rem(l1**2*z[0]-l0*l1*z[1]+l0**2*z[2]);assert evalx(ex[3]).is_zero()
 inp=[]
 for z in (rs[0],rs[2]):
  a,b,c=rmap(Ea,z);inp.append((evalx((a,b,c)),Ea.rem(l1*b-2*l0*c),c))
 out=norm_z(Ea,*inp,3,4);assert all(x.is_zero() for x in out);print('original A9: a3(rho)=0 and all three initial jets of fixed (3,4) fourth resultant vanish',flush=True)
 # Fourth projection on the independent source quartic ell_slope=0; original s-mask.
 Q4=o.QP([1,-20,180,-840,1400]);Q4/=Q4[4];D=E(cq(Q4));H=(6-18*S+9*S**2-S**3)/8;L=(G*S)**4-2*(G*S)**3+o.Q(9,7)*(G*S)**2-o.Q(2,7)*G*S+o.Q(1,70);ell=(3360*G**4-1960*G**3+360*G**2-20*G)/35
 N=D.rem(L-ell*H);E2=(S**2-4*S+2);Qm,rm=divmod(N,E2);assert rm.is_zero()
 xg=o.QP([0,0,0,0,1]).xgcd(Q4);assert xg[0]==1;Dm=D.mul(Qm,cq(xg[1]));assert D.atdeg(Dm,2)==1;M=D.mul(Dm,Dm)
 for z in cuts:assert D.mod_s(z,M).is_zero()
 print('original zero legendre slope, low-to-high 1,-20,180,-840,1400: d(s)^2 divides all ten physical projective cuts, d2=gamma^4',flush=True)
if __name__=='__main__':original()
