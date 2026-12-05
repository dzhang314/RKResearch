#!/usr/bin/env python3
"""Full original zero-tap exclusion. No expansion or storage of the giant integer resultant."""
from pathlib import Path
from functools import reduce
from itertools import combinations
from math import comb,factorial
import flint
from flint import fmpz_poly as ZZ,fmpq_poly as Q,nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
base=Path(__file__).resolve().parent.parent
old=base/'erk12-late-surplus-two-three-one-free-clock'/'check.py'
src=old.read_text();ns={'__file__':str(old)}
exec(compile(src[:src.index('def D5(')],str(old),'exec'),ns)
exec(compile(src[src.index('class BadSplit'):src.index('def doit(')],str(old),'exec'),ns)
ctx,norm,rows,data,prim,PR,BadSplit=(ns[k] for k in ('ctx','norm','rows','data','prim','PR','BadSplit'))
z,r,t,x=ctx.gens();f0,f1,f2=[rows[k] for k in ('fr','s0','s1')];Dpol=[f0,f1,f2]
A=data['A2'];ac=[ns['coeff'](A,i) for i in range(3)]
def divided(v,g):
 q,left=divmod(v,g);assert not left;return norm(q)
Rpol=[divided(norm(a.resultant(b,'t')),c) for a,b,c in [(f0,f1,z**15*r**5),(f0,f2,z**10),(f2,f1,z**10*ac[2]**10)]]
assert [v.degrees() for v in Rpol]==[(105,55,0,0),(110,60,0,0),(110,55,0,0)]
P=3*z*z-15*z+20;D=P*(3+z+r)-5*(z*z-7*z+12)-5*r*(z-2)**2
Qr=(-18*z**3+66*z**2-60*z)+(9*z**3-21*z**2-8*z+20)*r-2*(3*z**2-9*z+4)*r*r
guards=[r,r-1,r-2,r-z,D,Qr,ac[2],ac[1]**2-4*ac[2]*ac[0]]
def uni(q):
    d=q.to_dict();assert q.degrees()[1:]==(0,0,0);return ZZ([int(d.get((i,0,0,0),0)) for i in range(q.degrees()[0]+1)])
def trueboundary(j,degree):
  rr=[ctx.from_dict({(m[0],m[1],0,0):int(v) for m,v in f.to_dict().items() if m[2]==j}) for f in Dpol]
  g=reduce(lambda a,b:a.gcd(b),[a.resultant(b,'r') for a,b in combinations(rr,2)])
  fs=uni(g).factor()[1];ans=[f for f,m in fs if f.degree()==degree and m==1];assert len(ans)==1;return ans[0]
N8=trueboundary(5,8);N16=trueboundary(0,16);Z=ZZ([0,1])
Dlist=[(Z,1316),(Z-1,18),(Z-2,204),(Z-4,27),(3*Z**2-9*Z+4,10),(3*Z**2-15*Z+20,70),(3*Z**2-6*Z-4,18),(9*Z**3-39*Z**2+50*Z-12,20),(N16,1),(N8,1)]
hlist=[Q(f) for f in [3*Z**2-9*Z+4,3*Z**2-6*Z-4,9*Z**3-39*Z**2+50*Z-12,N8,N16]]
from hashlib import sha256
def encode_block(xs):
    buf=bytearray()
    for v in xs:
        j=int(v);w=abs(j).to_bytes(max(1,(abs(j).bit_length()+7)//8),'big');buf.append(int(j<0));buf.extend(len(w).to_bytes(4,'big'));buf.extend(w)
    return bytes(buf)
def decode_block(raw,count):
    xs=[];j=0
    for _ in range(count):
        assert j+5<=len(raw) and raw[j] in (0,1)
        sign=raw[j];n=int.from_bytes(raw[j+1:j+5],'big');j+=5
        assert 0<n<=len(raw)-j;v=int.from_bytes(raw[j:j+n],'big');xs.append(-v if sign else v);j+=n
    assert j==len(raw)
    return xs
def integer_identity(checkpoints=None):
    # Determinant degree cap before sampling, even if the specialization drops degree.
    assert [(q.degrees()[0],q.degrees()[2]) for q in prim]==[(71,55),(73,60)]
    cap=60*71+55*73;cost=sum(h.degree()*n for h,n in Dlist);assert (cap,cost)==(8275,1845)
    mx=8190-cost; assert mx==6345
    cs=[]
    for q in prim:
        gp={}
        for m,v in q.to_dict().items():gp.setdefault(m[2],{})[m[0]]=int(v)
        cs.append([ZZ([q.get(i,0) for i in range(max(q)+1)]) for j,q in sorted(gp.items())])
    vals=[];hashfile=Path(__file__).resolve().with_name('integer-blocks.sha256')
    expected={n:h for line in hashfile.read_text().splitlines() for h,n in [line.split()]};assert len(expected)==33
    root=None if checkpoints is None else Path(checkpoints)
    if root is not None:root.mkdir(parents=True,exist_ok=True)
    for band,low in enumerate(range(1,cap+2,256)):
        high=min(low+256,cap+2);name=f'block-{band:02d}.bin';path=None if root is None else root/name
        if path is not None and path.exists():
            raw=path.read_bytes();assert sha256(raw).hexdigest()==expected[name],name
            vals.extend(decode_block(raw,high-low));continue
        xs=[]
        for i in range(low,high):
            j=-i;a,b=[ZZ([p(j) for p in f]) for f in cs];assert (a.degree(),b.degree())==(55,60)
            d=reduce(lambda a,b:a*b,(q(j)**n for q,n in Dlist),1);assert d
            n,rem=divmod(a.resultant(b),d);assert not rem;xs.append(n)
        raw=encode_block(xs);assert sha256(raw).hexdigest()==expected[name],name
        if path is not None:
            tmp=path.with_suffix('.tmp');tmp.write_bytes(raw);tmp.replace(path)
        vals.extend(xs)
    k=mx+1;diff=ZZ(vals)*ZZ([(-1)**l*comb(k,l) for l in range(k+1)])
    assert all(diff[j]==0 for j in range(k,len(vals)))
    print('characteristic zero: 8276 exact integer resultants, degree cap 8275; divisor degree 1845, all order-6346 finite differences zero',flush=True)
def say(*args):pass
class KK:
 def __init__(self,h):
  self.h=h;self.Z=Q([0,1])%h
  z0=Q([]);o=Q([1]);self.zero,self.one=z0,o
  def iv(v):
   g,s,_=v.xgcd(h);assert g.degree()==0;return s/g[0]%h
  self.K=PR(z0,o,iv,lambda a,b:a*b%h)
 def raw(self,d):
  d=d.to_dict();K=self.K;gg={}
  for (i,j,k,l),v in d.items():assert l==0;gg.setdefault((j,k),{})[i]=int(v)
  rm=max(m[1] for m in d);tm=max(m[2] for m in d);out=[[self.zero]*(rm+1) for k in range(tm+1)]
  for (j,k),dd in gg.items():out[k][j]=Q([dd.get(i,0) for i in range(max(dd)+1)])%self.h
  return [K.tr(s) for s in out]
 def gcd(self,*x):
  p=self.K
  h=p.mon(x[0])
  for f in x[1:]:
   a,b=h,p.mon(f)
   while b:a,b=b,p.mon(p.rem(a,b))
   h=a
  return h
 def do(self,small):
  K=self.K
  qs=[self.raw(v) for v in Dpol];hs=[self.raw(q)[0] for q in Rpol]
  if not small:
   tcase=0 if self.h.degree()==16 else 5
   # find the literal r over the number field hosting exact t=0 (t=∞ in reciprocal chart)
   rs=self.gcd(*[q[tcase] for q in qs]);print('boundary',self.h.degree(),'r degree',len(rs)-1,flush=True)
   assert len(rs)==2;assert all(K.rem(f,rs)==[] for f in hs)
   rf=-rs[0]
   def ev(f):return sum((b*(rf**j%self.h)%self.h for j,b in enumerate(f)),self.zero)%self.h
   tc=[K.tr([ev(tj) for tj in f]) for f in qs]
   if tcase==5:tc=[K.tr(([self.zero]*max(0,6-len(f))+f[::-1])) for f in tc]
   g=self.gcd(*tc);print('boundary t/rev(t) literal gcd',len(g)-1,[str(v)[:50] for v in g],flush=True);assert g==[self.zero,self.one]
   return
  # Compute the smaller saturation on the three projected polynomials; keep all surviving r's
  rr=self.gcd(*hs);print('exact r-gcd degree',len(rr)-1,flush=True)
  dr=K.tr([v*(i+1) for i,v in enumerate(rr[1:])]);gg=self.gcd(rr,dr);rr,rem=K.quo(rr,gg);assert not rem;print('squarefree',len(rr)-1,flush=True)
  for g in guards:rr=K.saturate(rr,self.raw(g)[0])
  if len(rr)<=1:print('no finite eligible r',flush=True);return
  print('guarded r degree',len(rr)-1,flush=True);todo=[rr]
  while todo:
   d=todo.pop()
   try:
    B=PR([], [self.one],lambda v:K.invmod(v,d),lambda v,w:K.rem(K.times(v,w),d),K.plus,K.minus)
    rr=[B.tr([K.rem(tj,d) for tj in q]) for q in qs]
    g=B.gcd(B.gcd(rr[0],rr[1]),rr[2]);g=B.saturate(g,[[],[self.one]])
    print('remaining r degree',len(d)-1,'nonzero t gcd degree',len(g)-1,flush=True);assert len(g)==1
   except BadSplit as e:
    q,r=K.quo(d,e.args[0]);assert not r;todo.extend([e.args[0],q])
p=1009
def sift(m,axis):
    terms=m.to_dict();groups={}
    for mm,w in terms.items():
        exp=tuple(n for i,n in enumerate(mm) if i not in (0,axis))
        groups.setdefault((mm[axis],exp),{})[mm[0]]=int(w)%p
    return [(a,e,nmod_poly([d.get(i,0) for i in range(max(d)+1)],p)) for (a,e),d in groups.items()]
def momline(C,Q,z,r,t):
    X=Q.gen();I=lambda P:Q([C.zero()]+[v*C(i+1).inverse() for i,v in enumerate(P.coeffs())])
    P=3*z*z-15*z+20
    S5=-(X*(z-2)**2+z*z-7*z+12)*P.inverse();La=5*S5+3+z
    K=X*(X-2)*(X-z);Er=(X-1)*K;E=(X-r)*Er
    D=(r+La)*C(5).inverse();B=I(Er);Bs=I(X*Er)+La*B
    if D(r)==0 or Bs(r)==0:return ('bad:D,Bs',None)
    mr=-Bs(r)/D(r);Cs=K(r)**2/(2*mr);V=r+r*(r-1)*(2*z+1-3*r-5*Cs);tau=V*(r-2)*(r-z)/mr
    if V==C.zero() or tau==C.zero():return 'bad:tau',None
    pstar=-K*K.derivative()-5*Cs*Er+5*tau*B
    assert pstar(C(2))==-4*tau/C(3) and E(C(2))==0
    ps=[I(v) for v in (pstar,E)];w=[1,3,8,20]
    m=lambda q,j:sum((v*t**(-i)*C(factorial(i)*factorial(j))/C(factorial(i+j+1)) for i,v in enumerate(q.coeffs())),C.zero())/C(w[j-2])
    aa,bb=[[m(v,j) for j in range(2,6)] for v in ps]
    W=lambda i,j:aa[i]*bb[j]-aa[j]*bb[i]
    A,B,Cc,Dd,Ee,Gg=W(2,3),-W(1,3),W(1,2),W(1,2)+W(0,3),-W(0,2),W(0,1)
    det=A*(Dd*Gg-Ee*Ee)-B*(B*Gg-Ee*Cc)+Cc*(B*Ee-Dd*Cc)
    return ('hermite excluded' if det!=C.zero() else 'hermite survivor'),det
p=1009
rc={i:sift(v,1) for i,v in enumerate(Rpol)}
tc={i:sift(v,2) for i,v in enumerate(Dpol)}
def residue_hosts(h):
    p=1009
    C=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(v) for v in h]),fq_type='FQ_NMOD');Qp=fq_default_poly_ctx(C);zz=C.gen();zero=C.zero()
    def spec(sc,pars):
        out=[zero]*(1+max(a for a,e,d in sc))
        for i,e,d in sc:
            v=C([int(w) for w in (d%h).coeffs()])
            for b,j in zip(pars,e):
                if j:v*=b**j
            out[i]+=v
        return Qp(out)
    rt=[spec(g,[]) for g in rc.values()];assert any(q.degree()==d for q,d in zip(rt,[55,60,55]))
    gr=reduce(lambda a,b:a.gcd(b),rt);assert gr.degree()==1
    rr=-gr[0]/gr[1]
    return C,Qp,zz,rr,[spec(g,[rr,zero]) for g in tc.values()]
def mod_results():
    p=1009
    def proj(a,b,axis):
        cx=flint.nmod_mpoly_ctx.get(('z','u'),p,'lex')
        def cv(q):return cx.from_dict({(m[0],m[axis]):int(v)%p for m,v in q.to_dict().items() if int(v)%p})
        A,B=cv(a),cv(b);assert A.degrees()==(a.degrees()[0],a.degrees()[axis]) and B.degrees()==(b.degrees()[0],b.degrees()[axis])
        d=A.resultant(B,'u').to_dict();return nmod_poly([int(d.get((i,0),0)) for i in range(1+max(m[0] for m in d))],p)
    U=proj(prim[0],prim[1],2);assert U.degree()==8190
    cv=lambda q:nmod_poly([int(v) for v in q],p)
    for d,m in Dlist:
        hd=cv(d);assert hd.degree()==d.degree();U,rem=divmod(U,hd**m);assert not rem
    assert U.degree()==6345
    Zproj=proj(Rpol[0],Rpol[2],1);assert Zproj.degree()==10795
    gg=U.gcd(Zproj);fac=gg.factor()[1];assert gg.degree()==514 and sorted((h.degree(),m) for h,m in fac)==[(n,1) for n in [1,1,1,1,2,3,5,9,11,16,55,92,112,205]]
    for h,m in fac:
        C,Qp,Z,R,ts=residue_hosts(h);assert max(q.degree() for q in ts)==5
        gt=reduce(lambda a,b:a.gcd(b),ts);assert gt.degree()==1
        T=-gt[0]/gt[1];assert T!=C.zero()
        assert Z*(Z-1)*(Z-2)*R*(R-1)*(R-2)*(R-Z)*(3*Z**2-15*Z+20)!=C.zero()
        note,det=momline(C,Qp,Z,R,T); assert note=='hermite excluded' and det!=C.zero()
    print('1009: original degree 8190; deflated degree 6345; projected gcd squarefree 514; all 14 full finite fields have unit r,t pivots and nonzero Hermite determinant',flush=True)
    for n in [N16,N8]:
        h=cv(n);assert h.degree()==n.degree() and h.gcd(h.derivative()).degree()==0
        fl=h.factor()[1];assert all(m==1 for g,m in fl)
        for g,m in fl:residue_hosts(g)
    print('boundary fields: every displayed 1009-place has a unit r-leader and a single common r, bounding the characteristic-zero r-gcd',flush=True)
def monomial_planes():
    from fractions import Fraction
    nums=[]
    for i,j in combinations(range(2,7),2):
        rows=[[Fraction(factorial(k)*factorial(h),factorial(k+h+1)*s) for h,s in zip(range(2,6),[1,3,8,20])] for k in (i,j)]
        a,b=rows;w=lambda p,q:a[p]*b[q]-a[q]*b[p]
        A,B,C,H,E,F=w(2,3),-w(1,3),w(1,2),w(1,2)+w(0,3),-w(0,2),w(0,1)
        det=A*(H*F-E*E)-B*(B*F-E*C)+C*(B*E-H*C)
        assert det<0 and det.numerator%1009 and det.denominator%1009;nums.append(det.numerator)
    assert nums==[-1,-1,-1,-73,-1,-1,-19,-1,-1,-1]
    print('all ten monomial pivot pairs have a nonzero characteristic-zero moment-line determinant, also nonzero modulo 1009',flush=True)
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--small-only',action='store_true');ap.add_argument('--checkpoint-dir')
    args=ap.parse_args();monomial_planes()
    if not args.small_only:integer_identity(args.checkpoint_dir)
    for i in [0,1,2,3,4]:
        KK(hlist[i]).do(i<=2)
    mod_results()
