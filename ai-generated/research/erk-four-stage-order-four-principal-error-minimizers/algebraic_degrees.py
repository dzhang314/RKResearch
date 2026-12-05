import sympy as s
from itertools import combinations
x,y,t=s.symbols('x y t');Q=s.Rational
quintics=[8448*t**5+10976*t**4-2164*t**3-944*t**2+611*t-52,2816*t**5+4064*t**4-4436*t**3-1136*t**2+619*t-52]
P=(2*x*y+x-y+2)/5;D=6*x*y-2*x-8*y+11;R=(14*x*x*y+12*x*x-30*x*y*y+86*x*y+33*x+40*y*y+41*y+18)/(12*(1-2*x)*D)
quartics=[3328*t**4-19968*t**3+37888*t**2-14208*t-17,55*t**4+220*t**3+283*t*t-18*t-18]
for q in quartics:
 p=s.Poly(q,t);g,_=s.polys.numberfields.galois_group(p);assert p.is_irreducible and g.order()==24;print('quartic irreducible, Galois S4')
for name,q in [('unscaled',quintics[0]),('conventional',quintics[1])]:
 p=s.Poly(q,t);g,_=s.polys.numberfields.galois_group(p);assert p.is_irreducible and g.order()==120
 print(name,'quintic Galois S5')
for name,H,prime in [('unscaled',17*P**2/144+17*y*y/144+17*x*x/64+R*R,47),('conventional',17*P**2/144+5*y*y/4+x*x/2+9*R*R,37)]:
 a=s.fraction(s.cancel(s.diff(H,x)))[0];b=s.fraction(s.cancel(s.diff(H,y)))[0];rr=s.resultant(a,b,y);fac=s.factor_list(rr,x)[1];p=s.Poly(next(q for q,m in fac if s.degree(q,x)==28),x).primitive()[1];assert p.is_irreducible
 sub=s.subresultants(a,b,y);linear=s.Poly(sub[-2],y);assert linear.degree()==1 and not s.Poly(linear.LC(),x).rem(p).is_zero
 print(name,'linear subresultant has nonzero leading coefficient modulo the degree-28 factor')
 print(name,'resultant factors',[(s.degree(q,x),m) for q,m in fac]);print('other factors',[(q,m)for q,m in fac if s.degree(q,x)<28]);
 # modular degrees and irreducibility certificate via gcd of feasible degrees over primes
 n=p.degree();possible=set(range(1,n));modcert=[]
 for pr in s.primerange(3,250):
  mod=s.Poly(p,x,modulus=pr)
  if mod.degree()!=n or mod.gcd(mod.diff()).degree():continue
  degs=sorted(q.degree() for q,m in s.factor_list(mod)[1]);subset={0}
  for d in degs:subset|={k+d for k in subset}
  new=possible&subset
  if new!=possible:modcert.append((pr,degs));possible=new
  if not possible:break
 assert not possible
 mod=s.Poly(p,x,modulus=prime);degrees=sorted(q.degree()for q,m in s.factor_list(mod)[1]);assert mod.gcd(mod.diff()).degree()==0 and 23 in degrees
 print('irreducibility degree subset certificates',modcert);print('23-cycle',prime,degrees)
