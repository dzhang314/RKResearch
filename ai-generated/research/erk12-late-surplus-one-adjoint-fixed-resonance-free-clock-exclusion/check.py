from itertools import permutations,combinations
from math import prod
from sympy import QQ,sqrt
from sympy.polys.rings import ring
from flint import nmod_poly
import sys,time
p=10000019;roots=[6975565,5512784,5000010,4487236,3024455];sq=4417259
def plus(a,b):return [x+y for x,y in zip(pad(a,len(b)),pad(b,len(a)))]
def pad(a,n):return a+[0*a[0]]*max(n-len(a),0)
def times(a,b):
 c=[0*a[0]]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def sc(a,b):return [x*b for x in a]
def minus(a,b):return plus(a,sc(b,-1))
def subc(a,b):return minus(a,[b])
def onecase(X,rr,labels,ordr,t=None):
 o=rr(1,1)*X**0
 Gm,Gp=labels; slots=[Gm,Gp,X]
 h,a,b=[slots[i]for i in ordr];ws=[(5,5,0)[i]for i in ordr]
 xs=[o,2*o,h,a,b]
 B=lambda z:z*z*(z-2)**2*rr(1,4)
 J=lambda z:z**3*(3*z*z-15*z+20)*rr(1,48)
 IJ=lambda z:z**4*((z-3)**2+1)*rr(1,96)
 IB=lambda z:J(z)*rr(4,5)
 IzB=lambda z:z**4*rr(1,4)-z**5*rr(1,5)+z**6*rr(1,24)
 G=lambda z:(z-h)*B(z)
 S=lambda z:J(z)-rr(5,4)*G(z)
 IG=lambda z:IzB(z)-h*IB(z)
 IS=lambda z:IJ(z)-rr(5,4)*IG(z)
 def IN(z,u):
  V=lambda j:z**(j+4)*rr(1,j+4)-3*z**(j+3)*rr(1,j+3)+2*z**(j+2)*rr(1,j+2)
  return V(2)-(h+u)*V(1)+h*u*V(0)
 N=lambda z,u:z*(z-1)*(z-2)*(z-h)*(z-u)
 g1=G(o)
 if ws[2]:ga=[0*o,o];gb=[-8*g1*rr(1,ws[2]),-o*rr(ws[1],ws[2])]
 else:ga=[-8*g1*rr(1,ws[1])];gb=[0*o,o]
 while len(gb)>1 and not gb[-1]:gb.pop()
 qa=N(a,b);qb=N(b,a)
 def jg(z):
  return plus([qa*qb*IG(z)],plus(sc(subc(ga,G(a)),qb*IN(z,b)),sc(subc(gb,G(b)),qa*IN(z,a))))
 cols=[[[IN(z,a)]for z in xs],[[IS(z)]for z in xs],[jg(z)for z in xs]]
 if t is not None:
  def marker(z):
   y=z*t*rr(1,2)
   return y*(132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)
  cols.append([[marker(z)]for z in xs])
 jac=J(h);c=(h-2)*jac
 ds=[];bs=[]
 for vs in cols:
  Ds=lambda z:plus(sc(vs[1],3*(h-z)*jac),sc(vs[2],z-2))
  res=lambda i:minus(sc(vs[i],c),sc(Ds(xs[i]),S(xs[i])))
  ds.append(Ds(b))
  bs.append(plus(plus(sc(times(ga,vs[4]),(a-1)*g1*c),sc(times(gb,res(3)),(1-b)*g1)),
                 sc(times(times(ga,gb),res(0)),b-a)))
 fs={}
 for i,j in combinations(range(len(cols)),2):
  f=minus(times(ds[i],bs[j]),times(ds[j],bs[i]))
  while len(f)>1 and not f[-1]:f.pop()
  fs[i,j]=f
 return fs,[X,X-1,X-2,X-Gm,X-Gp,jac]
def res(A,B):
 if len(B)<len(A):return res(B,A)
 if len(A)==1:return A[0]**(len(B)-1)
 if len(A)==2:
  b,a=A;n=len(B)-1
  return sum(q*(-b)**i*a**(n-i) for i,q in enumerate(B))
 c,b,a=A
 if len(B)==3:
  f,e,d=B;L=e*a-d*b;K=f*a-d*c
 else:
  g,f,e,d=B
  L=d*(b*b-a*c)-e*a*b+f*a*a;K=d*b*c-e*a*c+g*a*a
 return a*K*K-b*K*L+c*L*L
def sat(f,gs):
 for gu in gs:
  assert gu
  while (d:=f.gcd(gu)).degree()>0:
   if hasattr(f,'exquo'):f=f.exquo(d)
   else:f=f//d
 return f
def reduce_poly(poly,X):
    co=[0]*(poly.degree()+1)
    for (n,),v in poly.items():
        a=0
        for c in v.to_list():
            den=int(c.denominator)
            assert den%p
            a=(a*sq+int(c.numerator)*pow(den,-1,p))%p
        co[n]=a
    return nmod_poly(co,p)
def main():
    from sympy import isprime
    K=QQ.algebraic_field(sqrt(15));rx,T=ring('T',K);o=T**0
    r=lambda a,b:o*a/b;delta=rx.ground_new(K.from_sympy(sqrt(15)))
    X=nmod_poly([0,1],p);u=X**0
    rq=lambda a,b:a*pow(b,-1,p)%p
    labs=[u*(1+j*sq*rq(1,5))for j in (-1,1)]
    assert isprime(p) and sq*sq%p==15 and len(set(roots))==5
    D=lambda t:(132*t**5-330*t**4+300*t**3-120*t*t+20*t-1)%p
    assert all(D(t)==0 for t in roots)
    from collections import Counter
    tab=Counter();tot=0
    for order in permutations(range(3)):
        F,guards=onecase(T,r,[o-delta/5,o+delta/5],order)
        a,b,c=F[0,1],F[0,2],F[1,2]
        assert a[-1] and b[-1] and c[-1]
        f,g=res(a,b),res(a,c)
        assert f and g
        common=f.gcd(g).monic()
        cert=sat(common,guards).monic()
        gd=reduce_poly(cert,X)
        # Integrality of the actual monic certificate, not of a residue-only scout.
        assert gd.degree()==cert.degree() and int(gd[gd.degree()])==1
        tab[(common.degree(),cert.degree())]+=1
        for t in roots:
            fs,_=onecase(X,rq,labs,order,t=t)
            deg=2 if order[0]==2 else 1
            def cpp(k):
                cap=1+deg+int(2 in k)
                assert len(fs[k])<=cap
                return pad(fs[k],cap)
            h=gd
            for i,j in [((0,1),(0,3)),((0,1),(1,3)),((0,2),(0,3))]:
                h=h.gcd(res(cpp(i),cpp(j)))
            assert h.degree()==0
            tot+=1
    assert tab=={(14,1):4,(100,15):2} and tot==30
    print('Six Q(sqrt(15)) candidate ideals: gcd degrees 14,14,14,14,100,100; after exact guard saturation degrees 1,1,1,1,15,15.')
    print('Every coefficient of each monic saturated polynomial is integral at the common fixed place; all 30 padded marker-resultant gcds are 1.')
    ct=Counter()
    for t in roots:
        G=[t*(1+j*sq*rq(1,5))*rq(1,2)%p for j in (-1,0,1)]
        for v in roots:
            half=(1-v*rq(1,2))%p;fg={0,1,*roots,*G};normal=fg|{half}
            assert len(normal)==11
            M11={(s,2*s%p)for s in normal-{0}if 2*s%p in normal}
            assert M11=={(rq(1,2),1),(G[1],t)}
            free_e={(s,2*s%p)for s in fg-{0} if 2*s%p not in normal}
            free_s={(r0*rq(1,2)%p,r0) for r0 in G}
            assert all(s not in normal for s,_ in free_s)
            assert len(free_e)==7 and len(free_s)==3 and free_e.isdisjoint(free_s)
            ct['11']+=len(M11);ct['12']+=len(free_e|free_s)
    assert ct=={'11':50,'12':250}
    print('Remaining necessary clock/donor/half/first-scale records: 50 at eleven numerical labels, 250 at twelve. No remaining abscissa is free.')
if __name__=='__main__':main()
