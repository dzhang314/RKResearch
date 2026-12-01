"""Independent univariate Sylvester values, interpolation in v and full quotient remainders."""
from certify import D,C,old,pols,F,json
import gridcheck as cf
def empirical(rows):
 E,B=pols();kmax=171
 for name,p,g,q,ex in rows:
  a=cf.evals(E,g,p);b=cf.evals(B,g,p);z=[]
  for y in range(kmax+1):z.append(cf.scalar([int(t(y))for t in a],[int(t(y))for t in b],p))
  u=cf.interp(z,p);d=F(q,p);assert u%d==F(ex,p) and u.gcd(d).is_one()
  print(name,p,g,'172 scalar x-resultants and independent Newton remainder agree')
if __name__=='__main__':empirical(json.loads((D/'direct-targets.json').read_text()))
