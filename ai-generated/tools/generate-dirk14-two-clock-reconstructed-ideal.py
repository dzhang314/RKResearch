"""Emit a reduced necessary ideal for the nonsymmetric two-clock inventory.

Arguments: characteristic (0 or prime > 13), phase (0 boundary only,
1 includes cofactor). Pipe to Singular. No completed general unit-ideal
certificate is claimed. The polynomial quotient is monic; scaled
residuals use only known distinct-clock denominators.
"""
import sympy as s,sys
prime=int(sys.argv[1]);phase=int(sys.argv[2])
assert (prime==0 or (prime>13 and s.isprime(prime))) and phase in (0,1)
Z,a,t,x,y,h,k=s.symbols('Z a t x y h k')
vars=a,t,x,y,h,k
D6=s.Poly(s.diff(s.legendre(7,2*Z-1),Z),Z).monic()
D5=s.Poly(s.diff(s.legendre(6,2*Z-1),Z),Z).monic()
T=s.Poly((Z-h)*D6.as_expr()-k*D5.as_expr(),Z)
Q=s.Poly((Z-a)*(Z-t)*(Z-x)*(Z-y),Z)
P,R=s.div(T,Q)
eq0=list(R.all_coeffs())
def rec(r,z,m):
 S=P.eval(r)*(z-m);T=-P.eval(z)*(r-m)
 den=2*(r-z)*(r-m)*(z-m)*(z-r)
 C=T-S;B=r*C-S*(z-r)
 PL=(Z-r)*(Z-z)
 bn=den*(-r-z-P.nth(2))+B+C*(-5*m+2*r+2*z)
 H=s.Poly(PL*(den*Z-bn),Z)
 eq=[B*den-C*bn]
 return C,den,H,eq
c,dc,U,eq=rec(0,a,x);v,dv,V,eq2=rec(1,t,y)
eq3=[]
if phase:
 B=U*V;E=s.rem(B,P);J=s.rem(D6,P)
 # Nonzero D6 at split roots means remainder J not zero.
 # Scale relation in remainder, plus middle equations
 ev=[E.nth(i) for i in range(3)];jv=[J.nth(i) for i in range(3)]
 eq3=[ev[i]*jv[l]-ev[l]*jv[i] for i in range(3) for l in range(i+1,3)]
 eq3 += [c*B.eval(x)*jv[i]-(6*c-dc)*ev[i]*D6.eval(x) for i in range(3)]
 eq3 += [v*B.eval(y)*jv[i]-(6*v-dv)*ev[i]*D6.eval(y) for i in range(3)]
guard=a*t*x*y*(a-1)*(t-1)*(x-1)*(y-1)*(a-t)*(a-x)*(a-y)*(t-x)*(t-y)*(x-y)*k
G=s.Poly(guard,*vars)
def fmt(q):
 q=s.Poly(q,*vars)
 return '+'.join('('+str(co)+')'+''.join('*'+str(v)+'^'+str(i) for v,i in zip(vars,mon) if i) for mon,co in q.terms()) or '0'
print('ring R='+str(prime)+',(a,t,x,y,h,k),dp;')
print('option(redSB);')
# quotient reduction first, then add guards via gcd before printing.
def prep(eq):
 out=[]
 for f in eq:
  f=s.Poly(f,*vars)
  if not f:continue
  while True:
   g=s.gcd(f,G)
   if g.total_degree()==0:break
   f=f.exquo(g)
  out.append(f)
 return sorted(out,key=lambda f:f.total_degree())
base=prep(eq0)
print('ideal J=std(ideal('+','.join(fmt(f.as_expr()) for f in base)+')); poly f;')
for group in [eq+eq2,eq3]:
 if phase==0 and group is eq3:break
 for f in prep(group):
  print('f=reduce('+fmt(f.as_expr())+',J); if(f!=0){J=std(J+ideal(f));} if (size(J)==1 && J[1]==1){print("UNIT");quit;}')
print('size(J); dim(J);')
print('LIB "elim.lib"; ideal K=sat(J,ideal('+fmt(guard)+'))[1]; size(K); dim(K); K; quit;')
