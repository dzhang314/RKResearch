from itertools import permutations, combinations
from math import isqrt
from importlib.util import spec_from_file_location, module_from_spec
from hashlib import sha256
from pathlib import Path
from os import environ, pathsep

# Reuse the byte-pinned finite-field arithmetic, including quadratic extensions.
parent = "dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-c2-uninterrupted"
here = Path(__file__).resolve().parent
roots = [here.parent] + [Path(p) for p in environ.get("RK_M5_INPUT_ROOTS", "").split(pathsep) if p]
expected = dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])[parent]
source = next((r/parent/"check_dual.py" for r in roots
               if (r/parent/"SHA256SUMS").is_file()
               and sha256((r/parent/"SHA256SUMS").read_bytes()).hexdigest()==expected), None)
assert source is not None
entries = dict((line.split(maxsplit=1)[1],line.split(maxsplit=1)[0])
               for line in (source.parent/"SHA256SUMS").read_text().splitlines())
assert sha256(source.read_bytes()).hexdigest() == entries[source.name]
spec = spec_from_file_location("pinned_dual", source)
module = module_from_spec(spec)
spec.loader.exec_module(module)
Field, roots_D = module.Field, module.roots_D

def cases(p):
 g=roots_D(p);SQ={}
 for v in range(p):SQ.setdefault(v*v%p,[]).append(v)
 for A,B in combinations(g,2):
  den=(A*A-4*A*B+B*B)%p
  assert den
  sig=-A*B*(A+B)*pow(den,-1,p)%p;F=Field(p)
  yield F,list(map(F.c,[A,B,sig])),2,list(map(F.c,g))
 for B,C0 in permutations(g,2):
  den=(B+C0)%p;assert den
  A=-(B*B-4*B*C0)*pow(den,-1,p)%p
  B0=-B*B*C0*pow(den,-1,p)%p
  disc=(A*A+4*B0)%p;sr=SQ.get(disc)
  vals=[(Field(p),((A+t)*pow(2,-1,p)%p,0)) for t in sr] if sr else [(Field(p,A,B0),(0,1))]
  for F,sig in vals:yield F,[sig,F.c(B),F.c(C0)],0,list(map(F.c,g))

def extr(F,X):
 a,b,c=X;z=F.c(0);one=F.c(1)
 mul,add,sub,div=F.mul,F.add,F.sub,F.div
 den=mul(F.c(5),mul(sub(a,mul(F.c(2),b)),sub(mul(F.c(2),a),b)))
 l=div(mul(F.c(6),F.pow(sub(a,b),2)),den)
 m=F.neg(div(mul(mul(a,b),add(a,b)),den))
 return div(sub(c,m),l)


def check_middle(F,X,si,t):
 z,one=F.c(0),F.c(1)
 if len(set(X+[t]))!=5 or z in X+[t]:return 'collision'
 a,b,c,d=X
 J=F.integrate(F.pmul([z,one],F.pmul([F.neg(a),one],[F.neg(b),one])))
 if any(F.zero(F.poly(J,x)) for x in X[:3]):return 'head-den'
 r=[F.inv(F.poly(J,x)) for x in X[:3]]
 I=[i for i in range(4) if i!=si]
 delta={i:F.inv(F.prod([F.sub(X[i],X[j]) for j in I if j!=i]+[F.sub(X[i],t)])) for i in I}
 def prim_sum(P):
  JP=F.integrate(P)
  a=F.sum(F.mul(F.mul(delta[i],r[i]),F.poly(JP,X[i])) for i in I if i!=3)
  b=F.mul(delta[3],F.poly(JP,X[3]))
  return a,b
 P=[z,one]
 for x in X:P=F.pmul(P,[F.neg(x),one])
 E0,E1=prim_sum(P)
 if F.zero(E1):return 'r4-den'
 r4=F.div(F.neg(E0),E1)
 if F.zero(r4):return 'r4zero'
 r.append(r4)
 Q=z
 for i in range(4):
  P=[z,one]
  for j in range(4):
   if i!=j:P=F.pmul(P,[F.neg(X[j]),one])
  m=F.poly(P,X[i]);P=[F.div(v,m) for v in P]
  V0,V1=prim_sum(P);V=F.add(V0,F.mul(V1,r4))
  Q=F.add(Q,F.mul(F.div(F.sub(X[i],t),r[i]),V))
 return 'full' if not F.zero(Q) else 'zero'

def check_late(F,X,si):
 z,one=F.c(0),F.c(1)
 if len(set(X))!=4 or z in X:return 'collision'
 a,b,c,d=X
 J=F.integrate(F.pmul([z,one],F.pmul([F.neg(a),one],[F.neg(b),one])))
 if any(F.zero(F.poly(J,x)) for x in X[:3]):return 'head-den'
 r=[F.inv(F.poly(J,x)) for x in X[:3]]
 I=[i for i in range(4) if i!=si]
 delta={i:F.inv(F.prod(F.sub(X[i],X[j]) for j in I if i!=j)) for i in I}
 cards=[]
 for i in range(4):
  P=[z,one]
  for j in range(4):
   if i!=j:P=F.pmul(P,[F.neg(X[j]),one])
  v=F.poly(P,X[i]);cards.append([F.div(k,v) for k in P])
 # Q0 from delta3 T W
 Q0=[z,z,z]
 def prim_aff(P):
  JP=F.integrate(P)
  return (F.sum(F.mul(F.mul(delta[i],r[i]),F.poly(JP,X[i])) for i in I if i!=3),
          F.mul(delta[3],F.poly(JP,X[3])))
 for i,P in enumerate(cards):
  p0,p1=prim_aff(P)
  if i<3:
   Q0[1]=F.add(Q0[1],F.div(p0,r[i]));Q0[2]=F.add(Q0[2],F.div(p1,r[i]))
  else:Q0[0]=F.add(Q0[0],p0);Q0[1]=F.add(Q0[1],p1)
 if F.zero(Q0[2]):return 'Q0-leading'
 # Polynomial ring quotient in t4/r4, coordinate (constant,r4)
 A=F.div(F.neg(Q0[1]),Q0[2]);B=F.div(F.neg(Q0[0]),Q0[2])
 Rzero=(z,z);Rone=(one,z);rr=(z,one)
 def Radd(x,y):return (F.add(x[0],y[0]),F.add(x[1],y[1]))
 def Rneg(x):return (F.neg(x[0]),F.neg(x[1]))
 def Rmul(x,y):
  return (F.add(F.mul(x[0],y[0]),F.mul(B,F.mul(x[1],y[1]))),
          F.add(F.add(F.mul(x[0],y[1]),F.mul(x[1],y[0])),F.mul(A,F.mul(x[1],y[1]))))
 def Rsmul(x,k):return (F.mul(x[0],k),F.mul(x[1],k))
 def Tadd(P,Q):
  W=[Rzero]*max(len(P),len(Q))
  for i,x in enumerate(P):W[i]=Radd(W[i],x)
  for i,x in enumerate(Q):W[i]=Radd(W[i],x)
  return W
 def Tmul(P,Q):
  W=[Rzero]*(len(P)+len(Q)-1)
  for i,x in enumerate(P):
   for j,y in enumerate(Q):W[i+j]=Radd(W[i+j],Rmul(x,y))
  return W
 def Dprim(P):
  JP=F.integrate(P);out=[Rzero]*3
  for i in I:
   poly=[one]
   for j in I:
    if i!=j:poly=F.pmul(poly,[X[j],F.neg(one)])
   k=F.mul(delta[i],F.poly(JP,X[i]))
   val=Rsmul(rr,k) if i==3 else (F.mul(k,r[i]),z)
   out=Tadd(out,[Rsmul(val,u) for u in poly])
  return out
 PH=[z,one]
 for x in X:PH=F.pmul(PH,[F.neg(x),one])
 Bpoly=Dprim(PH)
 Mpoly=[Rzero]*4
 for i,P in enumerate(cards):
  V=Dprim(P)
  v=rr if i<3 else Rone
  if i<3:v=Rsmul(v,F.inv(r[i]))
  fac=[Rsmul(v,X[i]),Rneg(v)]
  Mpoly=Tadd(Mpoly,Tmul(V,fac))
 # padded Sylvester resultant deg B<=2, deg M<=3, over R quotient
 # rows shifted descending, 3 B and 2 M.
 mat=[]
 for k in range(3):mat.append([Rzero]*k+list(reversed(Bpoly))+[Rzero]*(2-k))
 for k in range(2):mat.append([Rzero]*k+list(reversed(Mpoly))+[Rzero]*(1-k))
 det=Rzero
 for perm in permutations(range(5)):
  v=Rone
  for i,j in enumerate(perm):v=Rmul(v,mat[i][j])
  if sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))%2:v=Rneg(v)
  det=Radd(det,v)
 # det multiplication map on quotient; if norm nonzero, resultant unit.
 conj=(F.add(det[0],F.mul(A,det[1])),F.neg(det[1]));norm=Rmul(det,conj)
 assert F.zero(norm[1])
 return 'full' if not F.zero(norm[0]) else ('nonunit',tuple(Q0),det,norm)

if __name__=="__main__":
    for p,expected in [(202751,415),(202987,410)]:
        assert all(p%d for d in range(2,isqrt(p)+1)) and 429%p
        n=0
        for F,X,si,g in cases(p):
            t=extr(F,X)
            assert t != F.c(0) and t not in X and t not in g, (p,X,si,t)
            assert len(set(X))==3 and F.c(0) not in X and X[si] not in g
            for d in g:
                if d in X:continue
                m=check_middle(F,X+[d],si,t)
                l=check_late(F,X+[d],si)
                assert m=="full" and l=="full",(p,X,si,t,d,m,l)
                n+=1
        assert n==expected,(p,n,expected)
        print(f"p={p}: {n} complete root/role representatives; middle residual and late quadratic-quotient resultant norm nonzero.")
