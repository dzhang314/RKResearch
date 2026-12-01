"""Independent fixed-basis field convolution, formal-series quotient and scalar resultant controls."""
from certify import D,B,old,dirty,quartic,m,Q,F,json,places,SourceFileLoader
from flint import fmpq
grid=SourceFileLoader('quarticIndependentGrid',str(B/'gridcheck.py')).load_module()
def run():
 # Work in ascending v, so the inversion at the constant term is unrelated to leading-term monic division.
 main=[y%m for y in old.read('D42')];p=[Q([-6,100,-840,2240]),Q([3,-60,840,-2520]),Q([fmpq(17,2),-135,630,-1260]),Q([1])];dz=[t%m for t in old.read('D9')];assert all((x-dz[-1]*y)%m==Q([])for x,y in zip(dz,p))
 one,inv,_=p[0].xgcd(m);assert one==Q([1]);q=[]
 for i in range(16):q.append((inv*(main[i]-sum((p[k]*q[i-k]for k in range(1,min(i,3)+1)),Q([]))))%m)
 assert all(sum((p[k]*q[i-k]for k in range(4)if 0<=i-k<len(q)),Q([]))%m==y for i,y in enumerate(main));assert q[-1]
 E,S=dirty.pols();targets=json.loads((D/'direct-targets.json').read_text());assert len(targets)==2
 for _,p0,g,u,expected in targets:
  coef=lambda z:int(F(list(map(int,z.numer())),p0)(g))*pow(int(z.denom()),-1,p0)%p0
  mod=F([coef(z)for z in q],p0);assert mod.degree()==15 and list(map(int,mod))==u
  a=grid.evals(E,g,p0);b=grid.evals(S,g,p0);z=[grid.scalar([int(y(v))for y in a],[int(y(v))for y in b],p0)for v in range(172)];t=grid.interp(z,p0)
  assert t.degree()==171 and t%mod==F(expected,p0)and t.gcd(mod).is_one();print(p0,g,'ascending original quotient, exact 19-coefficient convolution, 172 independent padded x-determinants and full residual gcd matched',flush=True)
if __name__=='__main__':run()
