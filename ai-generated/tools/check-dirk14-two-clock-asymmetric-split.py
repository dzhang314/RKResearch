"""Symmetric proper Jacobi hull, asymmetric three-split allocations.

Run with a zero-based orbit index and characteristic 0, pipe to Singular.
No finite-field inference is used. An output UNIT certifies the rational
ideal after dividing by known nonzero distinct-clock factors. Cases not
completed must not be inferred from this generator alone.
"""
import itertools as it,sympy as s,sys
Z,u,v,w=s.symbols('Z u v w')
vars=u,v,w
D6=s.Poly(s.diff(s.legendre(7,Z),Z),Z).monic()
D5=s.Poly(s.diff(s.legendre(6,Z),Z),Z).monic()
hull=range(-3,4); vals={0:0,1:u,2:v,3:w,-1:-u,-2:-v,-3:-w}
def relab(q,p,sg):
 return tuple(0 if j==0 else (1 if j>0 else -1)*sg[abs(j)-1]*p[abs(j)-1] for j in q)
def orbit(q):
 for p in it.permutations((1,2,3)):
  for sg in it.product((-1,1),repeat=3):
   r=relab(q,p,sg)
   yield r
   yield (r[1],r[0],r[3],r[2])
qs=set(it.permutations(hull,4)); reps=[]
while qs:
 q=min(qs);qs.difference_update(orbit(q))
 split=set(hull)-set(q)
 if split=={-j for j in split}:continue
 reps.append(q)
if len(sys.argv)<2:
 print(reps,len(reps));sys.exit()
index=int(sys.argv[1]);prime=int(sys.argv[2]);q=reps[index]
a,t,x,y=[s.sympify(vals[j]) for j in q]
split=[s.sympify(vals[j]) for j in sorted(set(hull)-set(q))]
P=s.Poly(s.prod(Z-r for r in split),Z)
def rec(r,z,m):
 # common denominator for S,T and c. r,z,m distinct.
 S=P.eval(r)*(z-m);T=-P.eval(z)*(r-m)
 den=2*(r-z)*(r-m)*(z-m)*(z-r)
 C=T-S;B=r*C-S*(z-r)
 PL=(Z-r)*(Z-z)
 H=s.Poly(PL*(C*Z-B),Z)
 gg=s.Poly(s.cancel(s.diff(PL**2*(Z-m)*(C*Z-B),Z)/PL),Z)
 eq=(C*(den*P-gg+6*H)-den*H).all_coeffs()
 return C,den,H,eq
c,dc,U,eq=rec(-1,a,x);v0,dv,V,eq2=rec(1,t,y)
eq+=eq2
T=s.Poly(Z*(Z**2-u*u)*(Z**2-v*v)*(Z**2-w*w),Z)
kap=D6.nth(4)-T.nth(5)
eq+=s.Poly(T.as_expr()-Z*D6.as_expr()+kap*D5.as_expr(),Z).all_coeffs()
B=U*V
r=split[0];E=B.eval(r);J=D6.eval(r)
eq += [J*B.eval(z)-E*D6.eval(z) for z in split[1:]]
eq += [c*J*B.eval(x)-(6*c-dc)*E*D6.eval(x),v0*J*B.eval(y)-(6*v0-dv)*E*D6.eval(y)]
guard=u*v*w*(u*u-1)*(v*v-1)*(w*w-1)*(u*u-v*v)*(u*u-w*w)*(v*v-w*w)
def fmt(p):
 q=s.Poly(p,*vars)
 return '+'.join('('+str(co)+')'+''.join('*'+str(v)+'^'+str(i) for v,i in zip(vars,mon) if i) for mon,co in q.terms()) or '0'
# remove factors of guard from equations individually, cheaply via polynomial gcd.
G=s.Poly(guard,*vars)
polys=[]
for f in eq:
 f=s.Poly(f,*vars)
 if not f:continue
 while True:
  g=s.gcd(f,G)
  if g.total_degree()==0:break
  f=f.exquo(g)
 polys.append(f)
print('ring R='+str(prime)+',(u,v,w),dp;')

polys.sort(key=lambda f:f.total_degree())
print('option(redSB); ideal J=0; poly f;')
for f in polys:
 print('f=reduce('+fmt(f.as_expr())+',J); if(f!=0){J=std(J+ideal(f));} if (size(J)==1 && J[1]==1){print("UNIT");quit;}')
print('LIB "elim.lib"; ideal K=sat(J,ideal('+fmt(guard)+'))[1]; size(K); K; quit;')
