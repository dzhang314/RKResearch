"""Original quadratic base field, both complete proof places, and literal individual weights at fixed collisions."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import prod,factorial
from flint import nmod_poly as F, fq_default_ctx as FF, fq_default_poly_ctx as FP
import json,sys
R=Path(__file__).resolve().parent;old=SourceFileLoader('cleanCollisionOld',str(R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module();op=old.op
FAC=json.loads((R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/factors.json').read_text())['factors']['D42']
def cover(p,v):return F([sum(int(n)*pow(v,b,p)for a,b,n in FAC if a==i)for i in range(43)],p)
def irreducibles():
 units=[]
 for p,v in ((151,47),(383,138)):
  u=cover(p,v);assert (v*v-2*v-1)%p==0 and (2*v-2)%p and u.degree()==42;u=u*pow(int(u[42]),-1,p);X=F([0,1],p)
  for r in (6,14,21,42):
   f=(X.pow_mod(p**r,u)-X)%u
   if r<42:
    assert f.gcd(u).is_one();units.append((p,list(map(int,u)),list(map(int,f))))
   else:assert f.is_zero()
  print('quadratic base place',p,v,'D42 full irreducible 42, Frobenius guards 6,14,21,42')
 return units
def lins(rows,b,p):
 n=len(rows);a=[list(x)+[y]for x,y in zip(rows,b)]
 for i in range(n):
  k=next(k for k in range(i,n)if a[k][i]%p);a[i],a[k]=a[k],a[i];inv=pow(a[i][i],-1,p);a[i]=[t*inv%p for t in a[i]]
  for k in range(n):
   if k!=i:
    u=a[k][i];a[k]=[(j-u*h)%p for j,h in zip(a[k],a[i])]
 return [r[-1]for r in a]
def head(p,v,g):
 f=cover(p,v);assert (v*v-2*v-1)%p==0 and f.degree()==42 and not int(f(g)) and int(f.derivative()(g));K=FF(p,1);P=FP(K);gg=P([K(g)]);vv=P([K(v)]);x=P.gen();I=P.one();O=P.zero();H=op.head(gg,vv)
 C=[(O,I),(O,I),(2-gg*(2+3*x),2*I),(1-gg*(1+x),I)]
 for i,j in ((0,2),(1,3)):
  cut=old.cuts(gg,H,5,C);l=cut([i],[j]);C[i]=(I,O);r=cut([i],[j]);C[i]=(-l,r)
 t=op.spin([I],'NN',gg);u=[a-gg*(1+x)*b for a,b in zip(op.spin(t,'C',gg),t+[O])];t=op.spin(t,'N',gg);L=old.mix(t,'NN',H,gg);S=old.mix(u,'NN',H,gg);W=[L*a-S*b for a,b in zip(u,t)]
 D=[(C[i][1]-C[i][0],C[i][1])for i in (1,0)]+[(1-gg*(1+2*vv),I),(1-gg*(1+vv),I)]
 e=[cut([0],[2,3]),cut([0,1],[3]),old.cuts(gg,W,4,D)([0],[2,3])];G=e[0].gcd(e[1]).gcd(e[2]);assert e[0].degree()==3 and G.degree()==1
 x=-G[0]/G[1];cs=[g,g*(1+v)%p,g*(1+2*v)%p]+[int(a(x)/b(x))for a,b in C]+[(1-g)%p];assert len(set(cs))==8
 W=[a(x)for a in W];gv=K(g)
 def moment(i,j):return int(old.mix([K(0)]*i+[K(factorial(i))],'N'*j,W,gv)/40320)
 rows=[lins([[c**i for c in cs[:j+1]]for i in range(j+1)],[moment(i,4-j)for i in range(j+1)],p)for j in range(5)]
 N=[[]]
 for i,r in enumerate(rows[1:],1):N.append([((rows[i-1][k]-sum(r[h]*N[h][k]for h in range(k+1,i)))*pow(r[i],-1,p))%p for k in range(i)])
 assert all((sum(r)+g-c)%p==0 for r,c in zip(N,cs));taps=[rr[0]for rr in N[1:]]
 print('head',p,v,g,'short finite unit-cubic root',int(x),'clocks',cs[1:],'nonzero pivots',[r[-1]for r in rows],'source taps',taps)
 return cs[1:],taps
def collision(p,v,g,cs,n):
 T=(2-4*g)%p;c=cs[-1];res=[]
 assert len(set((T*z-z*z)%p for z in [g]+cs))==8
 for i in range(6):
  rr=(T-cs[i])%p;xs=cs+[rr];s=(rr*cs[i])%p;assert len(set(xs+[g]))==9
  b=lins([[z**j for z in xs]for j in range(8)],[pow(j+1,-1,p)for j in range(8)],p);known=[k for k in range(4)if k!=i];missing=[k for k in range(8)if k not in known];h={k:b[k]*n[k]%p for k in known}
  h.update(zip(missing,lins([[xs[k]**j for k in missing]for j in range(len(missing))],[-sum(h[k]*xs[k]**j for k in known)for j in range(len(missing))],p)))
  if i>=4:
   ff=sum(xs[k]**4*h[k]for k in range(8))%p;assert ff;res.append(('grade4',ff));continue
  assert all(b[k]for k in range(4,8));ns=h[6]*pow(b[6],-1,p)%p;nr=h[7]*pow(b[7],-1,p)%p;beta=(1+(s+c*c-T*c)*pow(g*g,-1,p))%p;nu=(nr-beta*ns)*pow(c-rr,-1,p)%p;nb=(beta*ns+nu*(c-cs[i]))%p
  gap=(nb-n[i])%p;zb=(h[i]-b[i]*n[i])*pow(gap,-1,p)%p;b[i]=(b[i]-zb)%p
  su=[(sum((b[k]*n[k]**2 if k<4 else h[k]**2*pow(b[k],-1,p))*xs[k]**j for k in range(8))+zb*nb**2*xs[i]**j)%p for j in (0,1)]
  assert all(su);res.append(('split',gap,zb,b[i],*su))
 print('six true cases',p,res);return [p,v,g,cs,n,res]
def run():
 units=irreducibles();store=[]
 for p,v,g in ((1009,571,895),(1031,474,292)):store.append(collision(p,v,g,*head(p,v,g)))
 return {'units':units,'places':store}
if __name__=='__main__':
 r=json.dumps(run(),separators=(',',':'))+'\n';f=R/'controls.json'
 if '--emit'in sys.argv:f.write_text(r)
 else:assert f.read_text()==r
