"""Original middle-clock collision and the remaining generic undetected true source branches."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import factorial
from flint import fmpz_mpoly_ctx as Multi,fq_default_ctx as Fq,fmpz_mod_poly_ctx as PC
import json,os
R=Path(__file__).resolve().parent;k=SourceFileLoader('previous',str(R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module();sy=k.sy;op=k.op

def collision(fs):
 S=Multi.get(('g','v','d'));g,v,d=S.gens();up=lambda p:S.from_dict({(int(i),int(j),0):n for (i,j),n in p.to_dict().items()});base=lambda p:sy.K.from_dict({(int(i),int(j)):n for (i,j,l),n in p.to_dict().items() if not l});q=lambda l,r:{i:up(a) for i,a in sy.cv(l,r).items()};a=q([0],[2]);b=q([1],[3]);C=[(-2*a[0]-(3*d+g-1)*a[4],2*a[1]+(3*d+g-1)*a[5]),(-b[0]-b[8]*d,b[2]+b[10]*d),(3*d+g-1,S.constant(2)),(d,S.constant(1))];E=2*C[1][0]-(3*d+g-1)*C[1][1]
 def eq(l,r):
  h=S.constant(0)
  for m,n in q(l,r).items():
   for j in l+r:n*=C[j][0 if m&(1<<j) else 1]
   h+=n
  return h
 F,G=eq([0],[2,3]),eq([0,1],[3]);assert [tuple(p.degrees()) for p in (E,F,G)]==[(12,6,2),(21,12,3),(32,18,3)]
 for p,want in zip((F,G,F+G),((70,42),(90,54),(90,54))):
  J=E.resultant(p,2);assert J.degrees()[2]==0 and tuple(base(J).degrees())==want and (base(J)%fs['D48']).is_zero()
 print('exact original D48 divides the three complete resultants of E with F,G,F+G, bidegrees (70,42),(90,54),(90,54)')

def regular(f,v,P,C,W,x,tag,aa):
 g=f(3);O=f(1);Z=f(0);Y=[a(x)/b(x) for a,b in C];xl=[g,g*(1+v),g*(1+2*v),Y[0],Y[1]];sigma=[g*(1+x),g*(1+3*x/2),1-Y[1],1-Y[0],1-g*(1+2*v),1-g*(1+v),1-g];assert all(not (c-g).is_zero() for c in sigma);a=f(aa);b=2-a;assert a*a-2*a-1==0 and a!=b;allc=[g*(1+a),g*(1+b)]+sigma;hh=op.head(g,v);W=[p(x) for p in W]
 def pol(cs):
  p=P.one()
  for s in cs:p*=P([-s,1])
  return p
 def mult(h):
  z=O
  for a in h:z*=a
  return z
 def rd(p,j,fin):return k.mix([n*factorial(i) for i,n in enumerate(p)],'N'*j,fin,g)/40320
 def cards(cs,j,fin):
  a=[]
  for i,c in enumerate(cs):
   h=[s for n,s in enumerate(cs) if i!=n];den=mult([c-s for s in h]);assert not den.is_zero();a.append(rd(pol(h),j,fin)/den)
  return a
 q7=rd(pol(sigma),0,[O]);assert not q7.is_zero()
 if tag=='D48':
  # Degrees of the first and second original d-polynomials and the marked collision, at this v place.
  d=P.gen();one=P.one();DD=[(P.zero(),one),(P.zero(),one),(3*d+g-1,2*one),(d,one)];cut=k.cuts(P([g]),op.head(P([g]),P([v])),5,DD)
  for i,j in ((0,2),(1,3)):
   w=cut([i],[j]);DD[i]=(one,P.zero());u=cut([i],[j]);DD[i]=(-w,u)
  F,G=cut([0],[2,3]),cut([0,1],[3]);E=2*DD[1][0]-(3*d+g-1)*DD[1][1];assert [t.degree() for t in (E,F,G)]==[2,3,3] and F.gcd(G).degree()==1
  assert sigma[1]==sigma[2] and allc[3]==allc[4];qq=rd(pol(allc[:4]+[allc[5]]),0,hh);assert not qq.is_zero();return [q7,qq],None
 assert all(a!=b for j,a in enumerate(allc) for b in allc[:j]);mu=[cards(xl[:j+1],4-j,W) for j in range(5)];M=[[]]
 for i in range(1,5):
  r=mu[i];assert not r[i].is_zero();M.append([(mu[i-1][s]-sum((r[j]*M[j][s] for j in range(s+1,i)),Z))/r[i] for s in range(i)])
 hl=[y-g for y in xl];hhat=[2*(3*v-2)*(t-g*v)*t-2*(4*v-(1+2*v-v*v)*(2-v))*sum((a*b for a,b in zip(row,hl)),Z) for t,row in zip(hl,M)];V=[None,None]+[cards(allc[:j+1],5-j,hh) for j in range(2,6)];assert not hhat[3].is_zero() and not hhat[4].is_zero();b4=V[5][4]/hhat[4];b5=V[5][5]/hhat[3];left=allc[:4]+allc[6:];out=[]
 for i,ci in enumerate(left):
  rest=left[:i]+left[i+1:];poly=pol(rest);out.append((rd(poly,0,[O])-b4*poly(allc[4])-b5*poly(allc[5]))/mult([ci-z for z in rest]))
 bvec=out[:4]+[b4,b5]+out[4:];assert all(not z.is_zero() for z in bvec) and all(sum((w*c**j for w,c in zip(bvec,allc)),Z)==O/(j+1) for j in range(8));h=[ci-g for ci in allc];u,vv=h[:2];Y=(h[2]**2-2*g*h[2]-g*g)/2;Z2=h[2]*Y/2;U=(Z2-vv*Y)/(u*(u-vv));Vv=(Z2-u*Y)/(vv*(vv-u));N=[[u],[vv,Z],[h[2]-U-Vv,U,Vv]]
 for j in (3,4,5):
  w=[Z]+V[j];prev=[Z]+V[j-1];assert not w[-1].is_zero();N.append([(prev[i]-sum((w[s]*N[s-1][i] for s in range(i+1,j+1)),Z))/w[-1] for i in range(j+1)])
 assert all(sum(row,Z)==h[i] for i,row in enumerate(N));early=[b*row[0] for b,row in zip(bvec,N)];last=[]
 for i,y in enumerate(allc[6:]):
  zs=allc[6:i+6]+allc[i+7:];poly=pol(zs);last.append(-sum((w*poly(c) for w,c in zip(early,allc)),Z)/mult([y-c for c in zs]))
 taps=early+last;assert all(sum((w*c**j for w,c in zip(taps,allc)),Z).is_zero() for j in range(5));qq=[sum((w*w/b*c**j for w,b,c in zip(taps,bvec,allc)),Z) for j in (0,1)];assert all(not y.is_zero() for y in qq);return [q7]+qq,(allc,bvec,taps)

def enc(a):return list(map(int,a.to_list()))
def solve(fs):
 out={}
 for tag in ('D42','D48'):
  ds=[]
  for d,n in sorted(sy.num(fs[tag]).factor()[1],key=lambda a:(a[0].degree(),tuple(map(int,a[0])))):
   if d.degree()==1:f=Fq(1009,1);v=f(-int(d[0])*pow(int(d[1]),-1,1009)%1009)
   else:f=Fq(modulus=PC(1009)(list(map(int,d))),var='v');v=f.gen()
   P,C,W,G=k.setup(f,v,tag);assert G.degree()==1;x=-G[0]/G[1];a,t=regular(f,v,P,C,W,x,tag,440);b,s=regular(f,v,P,C,W,x,tag,571);assert a==b
   if t:assert t[1][2:]==s[1][2:] and t[1][0]==s[1][1] and t[1][1]==s[1][0] and t[2][2:]==s[2][2:] and t[2][0]==s[2][1] and t[2][1]==s[2][0]
   row={'v':list(map(int,d)),'residuals':list(map(enc,a))}
   if t:row['physical']=[[enc(w) for w in h] for h in t]
   ds.append(row)
  out[tag]=ds;print(tag,'every original component place and BOTH donor orientations checked, v degrees',[len(h['v'])-1 for h in ds],'; all branch residuals nonzero')
 return out
if __name__=='__main__':
 f,_=sy.factors();collision(f);ans=json.dumps(solve(f),sort_keys=True,separators=(',',':'))+'\n';p=R/'control.json'
 if os.environ.get('RK8_EMIT')=='1':p.write_text(ans)
 else:assert p.read_text()==ans
