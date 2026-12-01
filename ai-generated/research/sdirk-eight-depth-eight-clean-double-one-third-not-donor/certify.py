"""Original rational/qua­d­ra­tic-field projections for an actual third-height donor coincidence."""
from symbolic import *
from flint import fmpq_poly
D=Path(__file__).resolve().parent
def primitive(z):
 c=z.content();return z//(c if z.leading_coefficient()>0 else -c)
def inputs():
 H,zz,C,e=prep();r=down(e[0]);s=down(leg(H,2));eta=down(Y);K=r.context();g,v,x=K.gens();raw=json.loads((R/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/factors.json').read_text())['factors'];L=K.from_dict({(i,j,0):int(a)for i,j,a in raw['L']})
 F=g**5*v**3*(v-1)**2*(v-2)*L;assert (r%F).is_zero()and(s%eta).is_zero();E=primitive(r//F);G=primitive(s//eta);S0=down(reading(Q*(h-globals()['x']),2,H,5));S=primitive(S0);assert [p.degrees()for p in (E,G,S)]==[(9,3,3),(11,3,3),(7,3,1)]
 return E,G,S,[int((r//F).leading_coefficient()//E.leading_coefficient()),int((s//eta).leading_coefficient()//G.leading_coefficient()),int(S0.leading_coefficient()//S.leading_coefficient())]
def run():
 E,G,S,units=inputs();K=E.context();g,v,a=K.gens();q=a*a-2*a-1
 def fixed(z):
  d=z.degrees()[2];return K.from_dict({(i,j,k):n*2**k*3**(d-k)for (i,j,k),n in z.to_dict().items()})%q
 T=fixed(S);rr=[]
 for z in (E,G):
  h0=fixed(z).resultant(T,1)%q;h1=h0.resultant(q,2);d=h1.to_dict();u=Z([int(d.get((i,0,0),0))for i in range(h1.degrees()[0]+1)]);rr.append(primitive(u))
 # resultant(h0,q) is the norm (q is monic quadratic, so exchanging the pair changes no sign).
 x0=Z([0,1]);assert [p.degree()for p in rr]==[88,92] and rr[0].gcd(rr[1])==x0**4
 jobs=[]
 for p in (1009,1031):
  fs=[F(list(map(int,f//x0**4)),p)for f in rr];assert [z.degree()for z in fs]==[84,88]and fs[0].gcd(fs[1]).is_one();jobs.append([p,*[list(map(int,z))for z in fs]])
 enc=lambda z:[[*map(int,k),str(a)]for k,a in sorted(z.to_dict().items())]
 print('original covariance, Legendre and collision rows (g,v,x): (9,3,3),(11,3,3),(7,3,1)');print('two quadratic norms on x=2a/3 have degrees 88,92 and exact Q[g] gcd g^4')
 return {'inputs':[enc(z)for z in (E,G,S)],'scales':units,'norms':[list(map(str,f))for f in rr],'units':jobs}
if __name__=='__main__':
 r=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(r)
 else:assert f.read_text()==r
