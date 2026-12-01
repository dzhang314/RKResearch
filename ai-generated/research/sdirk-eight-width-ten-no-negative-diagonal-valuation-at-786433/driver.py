from directions import *
def literaljet(d,f,B,kind):
 """Original gamma slice composed in two integral variables before exact one-variable Taylor expansion."""
 C=ZZ.get(('y','r'));y,r=C.gens();dg=max(i for i,j,k in d);q=Q(f);go={}
 for(i,j,k),c in d.items():
  t=int(dg-i)
  if t<=B:go.setdefault(t,{})[int(j),int(k)]=c
 out={}
 for t,v in go.items():
  h=C.from_dict(v);h=h.compose(1+r+y,r)if kind=='A'else h.compose(r,y);cs={}
  for(a,j),c in h.to_dict().items():
   if t+a<=B:cs.setdefault(int(a),{})[int(j)]=c
  for a,d0 in cs.items():
   b=Z([int(d0.get(j,0))for j in range(1+max(d0))]);w=Q(b);fm=1
   for j in range(B-t-a+1):
    k=(w/fm)%q
    if not k.is_zero():out[t,a,j]=k
    w=w.derivative();fm*=j+1
 return out
def coverage(K,dt):
 gr=groups(dt);m0=F(list(map(int,K.f.numer())),p);v0=[]
 for h,m in m0.factor()[1]:
  E=so.oldf.openfield(h,p);R=so.oldf.coord(E,h,p);P=FF(E);X=P.gen();ws={}
  for name,(dd,w)in gr.items():
   b=[P.zero()]*(dd+1)
   for(i,j,k),v in w.items():b[k]+=P([K.reduce(v,h,p,E)])*X**j
   ws[name]=b
  assert all(t.is_zero()for t in ws['S'][1:]);S=ws['S'][0];G=ws['G'];assert S.degree()==gr['S'][0]and len(G)==3 and G[2].degree()==0
  capsule=reduce(lambda a,b:a*b,[X*X+R*X+R*R/E(k)for k in(3,5)],P.one());assert capsule.gcd(capsule.derivative()).is_one()
  count=0
  for sf,e in S.factor()[1]:
   live=[(sf,[])]
   for n,w in ws.items():
    if n=='S':continue
    live=[(u,v)for x,b in live for u,v in split(b,w,x)if len(v)>1]
   for u,v in live:assert(capsule%u).is_zero()and len(v)==3;count+=u.degree()*(len(v)-1)
  assert count==8;v0.append((h.degree(),count))
 print('first two-slope coverage across each prime component',K.f.degree(),v0,flush=True)
def pbranch(nd,f,ds,alt):
 B=28;D=dict(ds);need=('S','G','extra010','extra011','extra020','extra021');dt={n:(B,literaljet(D[n],f,B,'P')if alt else getp(D[n],f,B))for n in need}
 coverage(NF(f),dt)
 for k in(3,5):
  K,r,d,y=genK(f,k);m=f.degree();ws={n:(c,{i:convert(v,r,K)for i,v in a.items()})for n,(c,a)in dt.items()};gr=groups(ws);G0=gr['G'][1]
  # Verify the displayed two exact G-law roots, their distinctness across ALL residue places, leading degree and field presentations.
  roots=readz(K,r,y,m);mf=F(list(map(int,K.f.numer())),p)
  for h,e in mf.factor()[1]:
   E=so.oldf.openfield(h,p);assert (not K.reduce(roots[0]-roots[1],h,p,E).is_zero())and(not K.reduce(G0[0,0,2],h,p,E).is_zero())
  for i,z in enumerate(roots):
   assert evalpol(gr['S'][1],y,z,K).is_zero()and evalpol(G0,y,z,K).is_zero()
   sh=apply(K,ws,y,z);assert not cone(K,sh);print('complete source-level shifted cone closed P',nd,'quadratic denominator',k,'G sheet',i,flush=True)
def abranch(f,ds,alt):
 n=f.degree();B=40 if n==1 else 18;need=('S','G','H-','H+','extra010','extra011','qrank010','qrank011')if n==1 else('S','G','extra010','extra011','extra020','extra021');D=dict(ds);K=NF(f)
 fs={k:(B,literaljet(D[k],f,B,'A')if alt else jetA(D[k],f,B))for k in need}
 for m in range(5):
  rr=cone(K,fs)
  if not rr:assert m==(3 if n==1 else 1);print('all A-centre embeddings eliminated after honest blowups',n,m,flush=True);break
  assert len(rr)==1;fs=apply(K,fs,*rr[0])
 else:raise AssertionError('unhandled A direction')
def pzero(ds):
 C=ZZ.get(('t','y','z'));t,y,z=C.gens();fs={};mod=lambda a:F(list(map(int,a.numer())),p)*pow(int(a.denom()),-1,p)
 for n,d in ds:
  m=max(i for i,j,k in d);w=min(m-i+k for i,j,k in d);q=C.from_dict({(int(m-i+k-w),int(k),int(j)):c for(i,j,k),c in d.items()})
  if n=='S':
   assert w==12 and not int(d.get((m,0,12),0))%p==0
   rr=Z([int(q.to_dict().get((0,j,0),0))for j in range(19)]);assert rr.degree()==12 and rr==rr[12]*Z([0,1])**12 and int(rr[12])%p
  a=q.to_dict();e=min(sum(k)for k in a);fs[n]=C.from_dict({k:v for k,v in a.items()if sum(k)==e})
 GG=(4*t*y-z*z)*(t+z)**3;c,r=divmod(fs['G'],GG);assert r.is_zero()and c.is_constant()and int(c.to_dict()[0,0,0])%p
 assert int(fs['S'].to_dict().get((0,12,0),0))%p
 x=Q([0,1])
 for n in ('sum','collision'):
  h=Q([]);v=F([],p)
  for k,L in fs.items():
   q=sum((int(c)*x**j*(-1)**e if n=='sum'else int(c)*x**(2*j+e)/4**j for(i,j,e),c in L.to_dict().items()),Q([]));h=h.gcd(q);v=v.gcd(mod(q))
  assert h.is_one()and v.is_one();print('P origin, twice rescaled: exhaustive tangent branch empty over original rationals and residue',n,flush=True)
def run(alt):
 d=prepare(alt);pts=factorbase(d);pzero(d)
 for n in (1,14):abranch(pts['A',n],d,alt)
 for n in (2,3):pbranch(n,pts['P',n],d,alt)
 print('gamma-negative: all 270 boundary intersections accounted via six centres and all residue embeddings; this proof does not test positive valuation',flush=True)
if __name__=='__main__':run('--literal'in sys.argv)
