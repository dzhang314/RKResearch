from charts import *
from hashlib import sha256
import json
F=data.field;C=F.C;cn0=F.nf;Qx=F.z;places=((233,85,86,189),(65537,3669,4081,46397))
def cp0(f):return list(map(int,f))
def normalize(gs,h,C,tupled):
 qs=[]
 for z in gs:
  co=z.v if tupled else [z];fs=[]
  for w in co:
   f,r=C.euclidean_divrem(w,h);assert r.is_zero()and f*h==w;fs.append(f)
  qs.append(fs)
 return qs
def key(Q):return sha256(('|'.join(';'.join(map(repr,F.coef(v)))for row in Q for v in row)).encode()).hexdigest()
def original():
 K,r=cubic([C(4),C(3),C(-6),C(1)],C,lambda a:C(1)/a,True);q=C(F.q);u=C(F.u);y=Qx
 assert r**3-6*r*r+3*r+4==K(0)
 out=[]
 for mode in ('four','five'):
  A=anchor(K(q),K(u),r,K(y),K,K.inv,mode);exp=3 if mode=='four'else 2;Q=normalize(A,(y-3*q)**exp,C,True);out.append(Q)
  print(mode,'cubic-field second anchor: paid old collision exponent',exp,'residual maximum degrees',[max(map(F.dg,fs))for fs in Q],key(Q))
  A,h=singleton(q,u,y,C,lambda a:C(1)/a,mode);assert F.dg(h)==1;ex=4 if mode=='four'else 3;Q=normalize(A,h**ex,C,False);out.append(Q)
  print(mode,'symmetric singleton anchor: paid linear cubical head factor exponent',ex,'residual degrees',[F.dg(a[0])for a in Q],key(Q))
 L,den=late(F.q,F.u,cn0,lambda v:cn0(1)/v);assert not den.is_zero()
 G,f=cubic(L,cn0,lambda v:cn0(1)/v,False)
 for mode in ('four','five'):
  b,s,W,D=lateprobe(G(F.q),G(F.u),list(map(G,L)),f,mode,G,G.inv)
  for v in (b,W,D):assert v*v.inv()==G(1)
  print(mode,'unanchored late cubic: sum slope, D and singleton obstruction all units in entire original quotient',sha256(repr([v.v for v in (b,s,W,D)]).encode()).hexdigest())
 return out
def main():
 O=original()
 from wide import Bi,reducer
 red=reducer([r[:3]for r in places])
 def reduce_poly(f):
  A=[[]for _ in places]
  for a in F.coef(f):
   z=red(Bi({(0,0):a}))
   for k,v in enumerate(z):A[k].append(int(v[0])if v else 0)
  return [NP(v,p)for v,(p,*_)in zip(A,places)]
 def redrows(Z,i):
  out=[]
  for j in range(len(places)):
   p,q,u,t=places[j];out.append([sum((z[j]*pow(t,k,p)for k,z in enumerate([reduce_poly(w)for w in row])),NP([],p))for row in Z])
  return out
 RR=[redrows(z,k)for k,z in enumerate(O)];receipt={}
 for j,(p,qa,ua,xx)in enumerate(places):
  x=NP([0,1],p);C0=lambda v:NP([v],p);iv=lambda a:C0(pow(int(a[0]),-1,p));q,u=C0(qa),C0(ua);assert (xx**3-6*xx*xx+3*xx+4)%p==0 and (3*xx*xx-12*xx+3)%p
  box=[]
  for m,mode in enumerate(('four','five')):
   aa=anchor(q,u,C0(xx),x,C0,iv,mode);bb,h=singleton(q,u,x,C0,iv,mode)
   for z,(A,H)in enumerate(((aa,(x-3*q)**(3 if m==0 else 2)),(bb,h**(4 if m==0 else 3)))):
    qs=[divmod(f,H)for f in A];assert all(not r for f,r in qs);qs=[f for f,r in qs];k=2*m+z
    assert qs==RR[k][j];assert qs[0].degree()==max(map(F.dg,O[k][0]))
    for t in range(1,100):
     g0=sum((f*pow(t,i,p)for i,f in enumerate(qs[1:])),NP([],p));gcd,a,b=qs[0].xgcd(g0)
     if gcd.is_one():break
    assert gcd.is_one() and qs[0]*a+g0*b==gcd
    box.append(dict(t=t,f=cp0(qs[0]),g=cp0(g0),a=cp0(a),b=cp0(b)))
  from flint import fmpz_mod_ctx as FF
  H=FF(p);iv=lambda t:H(1)/t;L,d=late(H(qa),H(ua),H,iv);roots=NP(list(map(int,L)),p).roots();assert len(roots)==3 and all(e==1 for f,e in roots)
  line=[]
  for rt,_ in sorted(roots,key=lambda pair:int(pair[0])):
   r=H(int(rt));v=[]
   for mode in ('four','five'):
    b,s,W,D=lateprobe(H(qa),H(ua),L,r,mode,H,iv);assert all(zz!=H(0)for zz in (b,W,D));v.append([int(b),int(s),int(W),int(D)])
   line.append([int(rt),v])
  receipt[str(p)]=[box,line];print(p,'four full reduced anchored systems with Bezout units; nonanchored cubic all roots and two unnormalized [sum slope,sum,unit,D] lifts',line)
 dest=Path(__file__).with_name('controls.json');ans=json.dumps(receipt,sort_keys=True,separators=(',',':'))+'\n'
 if '--emit'in sys.argv:dest.write_text(ans)
 else:assert dest.read_text()==ans
if __name__=='__main__':main()
