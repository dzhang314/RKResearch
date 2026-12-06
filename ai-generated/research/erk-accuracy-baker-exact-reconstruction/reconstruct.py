"""Nearby algebraic reconstruction of Baker's 21-stage order-ten chart."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
for p in (HERE.parent/'hairer-ono-exact-reconstruction',HERE.parent/'erk-accuracy-hairer-ono-curtis-exact-reconstruction',HERE.parent/'feagin-exact-reconstruction',HERE.parent/'erk-accuracy-feagin-exact-reconstruction'):
 if p.exists():sys.path.insert(0,str(p))
from feagin import *
from feagin12 import third
from fractions import Fraction
def near(v,L=10**12):
 x=Fraction(str(v)).limit_denominator(L);return Q(x.numerator,x.denominator)
def parse(path):
 raw=path.read_text();v=raw.split('function constructBaker10(')[1].split('\nend\n')[0];N=21
 d={}
 for k,x,y,val in re.findall(r'(A|c|α|αEEst)\[(\d+)(?:,\s*(\d+))?\]\s*=\s*convert\(\s*T,\s*big"([^"]+)"\s*\)',v):
  d[k,int(x)-1,int(y)-1 if y else -1]=Q(val.replace('-.','-0.'))
 c=tuple(d.get(('c',i,-1),Q(0))for i in range(N));b=tuple(d.get(('α',i,-1),Q(0))for i in range(N));A=tuple(tuple(d.get(('A',i,j),Q(0))for j in range(i))for i in range(N));bb=tuple(d.get(('αEEst',i,-1),Q(0))for i in range(N))
 assert max(abs(sum(row)-x)for row,x in zip(A,c))<Q(1,10**70) and abs(sum(b)-1)<Q(1,10**70)
 return dict(c=list(map(str,c)),b=list(map(str,b)),embeddedDifference=list(map(str,bb)),A=[list(map(str,r))for r in A],sourceSha256=sha(path))
def setup(z):
 c0,b0,A0=tuple(map(Q,z['c'])),tuple(map(Q,z['b'])),tuple(tuple(map(Q,r))for r in z['A'])
 # Source c6 and tail c12..19 are finite rational data; c10 is a simple
 # repeat rational. Choose first high-order stage c11 nearby rational.
 # Stage12's extra moment condition, together with c10=2*c12/3,
 # reduces to (T/c12-1)^2*(39(T/c12)^2-80(T/c12)+40)=0.
 # Select the source smaller root of the quadratic exactly.
 c12=c0[12];assert abs(c0[10]-Q(2,3)*c12)<Q(1,10**65)
 base=Algebra(['x'],[[10]]);g=F(base)
 d=g.c(Q(2,3)*c12);T=g.scale(g.sub(g.c(40),g.scale(base.generators['x'],2)),c12/39)
 def P(x,k):return g.power(x,k)
 def product(a,b):return g.mul(a,b)
 A0q=g.sub(g.scale(product(d,P(T,3)),Q(1,3)),g.scale(P(T,4),Q(1,4)))
 B0=g.sub(g.scale(P(T,3),Q(1,3)),g.scale(product(d,P(T,2)),Q(1,2)))
 C0=g.sub(g.scale(product(d,P(T,4)),Q(1,4)),g.scale(P(T,5),Q(1,5)))
 A1=g.sub(g.scale(product(d,P(T,4)),Q(1,4)),g.scale(P(T,5),Q(1,5)))
 B1=g.sub(g.scale(P(T,4),Q(1,4)),g.scale(product(d,P(T,3)),Q(1,3)))
 C1=g.sub(g.scale(product(d,P(T,5)),Q(1,5)),g.scale(P(T,6),Q(1,6)))
 D=g.sub(product(A0q,B1),product(A1,B0))
 S=g.div(g.sub(product(C0,B1),product(C1,B0)),D)
 P0=g.div(g.sub(product(A0q,C1),product(A1,C0)),D)
 disc=g.sub(g.power(S,2),g.scale(P0,4));K=G.lcm(*(Q(x).denominator for x in disc));N=tuple(int(x*K*K)for x in disc)
 r=Algebra(['x','u'],[[10],N]);f=F(r)
 S,d,T=[lift(a,4)for a in (S,d,T)]
 a=f.scale(f.add(S,f.scale(r.generators['u'],Q(1,K))),Q(1,2))
 b=f.scale(f.sub(S,f.scale(r.generators['u'],Q(1,K))),Q(1,2))
 c8,c9,c10,c11,c6=a,b,d,T,f.c(c0[6])
 c7=third(f,c8,c9,c10);c5=third(f,c6,c7,c8)
 def second(a,b):return f.mul(b,f.div(f.sub(f.scale(a,4),f.scale(b,3)),f.sub(f.scale(a,6),f.scale(b,4))))
 c4=second(c5,c6);c3=second(c4,c5);c2=f.scale(c3,Q(2,3));c1=f.scale(c2,Q(2,3))
 c=(f.zero,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,*map(f.c,c0[12:20]),f.one)
 assert len(c)==21
 # Preserve the author's last output weight to high accuracy, solve the
 # ten quadrature equations exactly on the other ten output clocks.
 b=[f.zero]*21;b20=near(b0[20]);b[20]=f.c(b20)
 J=(0,*range(11,20));pol=f.cardinal(tuple(c[i]for i in J));assert len(J)==10
 for i,P0 in zip(J,pol):b[i]=f.sub(f.pint(P0,f.zero,f.one),f.mul(b[20],f.peval(P0,f.one)))
 b=tuple(b);assert all(f.dot(b,[f.power(v,k)for v in c])==f.c(Q(1,k+1))for k in range(10))
 print('source clocks/b discrepancies',discrepancy(f,c,c0),discrepancy(f,b,b0),'b20',str(b20),flush=True)
 assert discrepancy(f,c,c0)<1e-75 and discrepancy(f,b,b0)<1e-12
 keys,E,meta=identify(f,c,b,A0,c0,b0,pairs=[],p=10)
 E=[v for v in E if v[0][0] not in ('rational','signed-copy')]
 # d1 and d2 do not have repeated clock pairs. Their moment
 # annihilation, including the genuinely extra k>=6 rows, is linear in A.
 for a in (1,2):
  for k in range(10-a-1):
   coeff={j:f.prod((b[i],f.power(c[i],a),f.power(c[l],k)))for j,(i,l)in enumerate(keys)}
   coeff={j:v for j,v in coeff.items()if any(v)}
   rhs=f.scale(f.sum(f.prod((w,f.power(x,k),f.sub(f.one,f.power(x,a+1))))for w,x in zip(b,c)),Q(1,a+1))
   E.append((('backward-moment',a,k),coeff,rhs))

 print('equations',len(E),'variables',len(keys),flush=True)
 R,F0=eliminate(f,E,len(keys));print('affine rank',len(R),'free',[keys[j]for j in F0],flush=True)
 return f,c,b,c0,b0,A0,keys,R,F0,meta
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--parse',type=Path);a=p.parse_args()
 if a.parse:dump('source-decimals.json',parse(a.parse))
 f,c,b,c0,b0,A0,K,R,F0,M=setup(json.load(open('source-decimals.json')))
 print('verified initial exact affine equation system; complete.py performs final order contractions')
