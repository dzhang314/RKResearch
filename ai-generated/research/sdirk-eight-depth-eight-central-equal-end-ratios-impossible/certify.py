"""Original degree-72 covering field, its three cubic boundary fields, and true square determinants."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import sys,json
from flint import fmpz_poly as Z,fmpq_poly as Q,nmod_poly as P,fq_default_ctx as FF,fq_default_poly_ctx as FP
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-eight-central-twin-clocks-distinct'))
import equations as eq
ce=SourceFileLoader('twinEqualOriginalPhysical',str(D.parent/'sdirk-eight-depth-eight-double-four-finite-diagonals/certify.py')).load_module()
places={72:[(1009,202),(1019,609)],24:[(1009,1006),(1061,782)],120:[(1009,974),(1019,487)],336:[(1019,992),(1021,765)]}
def co(z):return list(map(int,z))
def lift(src,f):
 d=src.to_dict();n,m=src.degrees();a=[Q([d.get((i,j),0)for i in range(n+1)])%Q(list(f))for j in range(m+1)]
 while a and a[-1].is_zero():a.pop()
 assert a;ex=[]
 for c in [0,1,2]:
  n=0
  while True:
   b=a[1:]
   for j in reversed(range(len(b)-1)):b[j]+=c*b[j+1]
   if not(a[0]+c*b[0]if b else a[0]).is_zero():break
   a=b;n+=1
  ex.append(n)
 return a,ex
def red(a,p,g):return P([sum(int(z.numerator)*pow(int(z.denominator),-1,p)*pow(g,i,p)for i,z in enumerate(h))%p for h in a],p)
def coords(h):return [int(a)for a in h.to_list()]
def vec(h):return [int(q.to_list()[0])if not q.is_zero()else 0 for q in h]
def run():
 h=eq.physical();m,e=eq.diag(h[0]),eq.diag(h[3]);r=m.resultant(e,1);dd=r.to_dict();assert all(not j for i,j in dd);r=eq.prim(Z([dd.get((i,0),0)for i in range(r.degrees()[0]+1)]));facs=r.factor()[1];ids={};ds=[]
 for f,i in facs:
  if f==Z([0,1]):assert i==48;continue
  tag=72 if f.degree()==72 else int(f.leading_coefficient());ids[tag]=f
  assert (f.degree(),i)==({24:(3,2),120:(3,4),336:(3,6),72:(72,1)}[tag])
 assert set(ids)==set(places)and r.degree()==156;print('original equal-end M,K02 degree-156 gamma resultant: g^48 f24^2 f120^4 f336^6 f72; all four primitive irreducible')
 data={'fields':{},'sites':[],'units':[]}
 for tag in (24,120,336,72):
  f=ids[tag];data['fields'][str(tag)]=co(f);src=[lift(z,f)for z in [m,e]];mask=[z[1]for z in src];degrees=[len(a)-1 for a,w in src]
  ex={24:[0,0,1],120:[0,1,0],336:[1,0,0],72:[0,0,0]}[tag]
  assert mask==[ex,ex] and degrees==([6,18]if tag==72 else[5,17]);print('original field',tag,'true ratio orders at 0,1,2',ex,'strict input degrees',degrees)
  for p,g in places[tag]:
   F=P(co(f),p);assert F.degree()==f.degree()and not F(g)and F.derivative()(g)
   w=[red(h,p,g)for h,_ in src];assert [x.degree()for x in w]==degrees
   gcd=w[0].gcd(w[1]);jobs=[q//gcd for q in w];data['units'].append([p,co(jobs[0]),co(jobs[1]%jobs[0])])
   if tag!=72:
    assert gcd.is_one();print('  simple place',p,g,'strict common u gcd = 1');continue
   assert gcd.degree()==1;u=-int(gcd[0])*pow(int(gcd[1]),-1,p)%p;assert u not in (0,1,2)and(1+2*u-u*u)%p
   k=FF(p,1);q=FP(k);g0=k(g);s=k(u);a,ch,c0,c1=ce.center(g0,s,s,q);assert ch.degree()==2 and ch.is_irreducible() and ch.gcd(ch.derivative()).degree()==0
   delta=ce.actual(q,ch,g0,s,a,c0,c1);w,cols=ce.actual(q,ch,g0,s,a,c0,c1,True)
   assert not delta.is_zero();site=dict(p=p,g=g,u=u,central=vec(ch),strictResidual=vec(delta),w=[vec(v)for v in w],cols=[[vec(v)for v in c]for c in cols]);data['sites'].append(site)
   print('  simple place',p,g,'unique initial ratio',u,'full irreducible middle quadratic',vec(ch),'actual d^2 residual',vec(delta),'four chain controls zero')
 dst=D/'controls.json'
 if '--emit'in sys.argv:dst.write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert data==json.loads(dst.read_text())
if __name__=='__main__':run()
