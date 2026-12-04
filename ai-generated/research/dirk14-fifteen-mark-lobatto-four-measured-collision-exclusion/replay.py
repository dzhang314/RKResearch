from intervals import *
from elimination import polys,prim,ss,mm,fmpz_poly
from itertools import product

def uni(r):
 assert r.degrees()[1]==0
 d=r.to_dict()
 return fmpz_poly([int(d.get((i,0),0)) for i in range(int(r.degrees()[0])+1)])
def factors(f):return {q.degree():(q,a)for q,a in f.factor()[1]}
def spec(f,s):
 d=f.to_dict();ds,dm=map(int,f.degrees())
 return P([P([int(d.get((i,j),0))for i in range(ds+1)])(s) for j in range(dm+1)])
def tdet(p,q,m):
 b=p(O+(m-O)*X);d=q(O+(m-O)*X);v=P([sum((b[j]/(j-i+1)for j in range(i+1,6)),Z)for i in range(5)])*(X-1)
 return M([[h[j]for j in range(9)]for h in [v*X**i for i in range(4)]+[X*d]+[b*X**i for i in range(4)]]).det()
def mark(p,s):
 rr=[(1-u)*s,u*s];return fit0(rr,[p(v)/(s**4*oldmark[i+2])for i,v in enumerate(rr)])
def phi(p,s):return p(s)-oldmark[4]*s**4*mark(p,s)(s)

ps,F,G=polys()
assert F.degrees()==(10,5) and G.degrees()==(51,86)
fac=(mm-1)**25;assert not G%fac;G=G//fac
assert G.degrees()==(51,61) and G%(mm-1)
r=factors(uni(prim(F.resultant(G,'m'))))
assert {d:k for d,(q,k)in r.items()}=={1:5,6:45,40:5,360:1}
bp=factors(uni(prim(F.resultant(ps[5],'m'))))
assert set(bp)=={6,40} and all(bp[d]==(r[d][0],k)for d,k in ((6,5),(40,1)))
assert list(r[1][0].coeffs())==[0,1]
assert list(r[6][0].coeffs())==[1,-27,225,-825,1485,-1287,429]
j6,t40=[P(list(r[d][0].coeffs()))for d in (6,40)]
print('integer elimination: bidegrees (10,5) and (51,61); primitive m-resultant factors s^5 J6^45 V40^5 U360; degree-drop resultant J6^5 V40')
# A single real embedding; all five roots at this embedding are real by disjoint signs.
st=bracket(t40,'.33309535','.00000005',485);ff=spec(F,st);gg=spec(G,st);pa=spec(ps[5],st)
rt=[bracket(ff,cen,'.00001',140)for cen in ('.02305954','.35652811','.60652296','.79776328','.93656891')]
assert len(rt)==5 and ff.degree()==5 and pa.degree()==5
assert all(0 not in gg(v) and 0 not in pa(v)for v in rt[1:])
assert 0 in gg(rt[0]) and 0 in pa(rt[0])
print('degree 40: five disjoint sign-changing real m intervals at one algebraic scale; four exclude G and p5, the remaining root has exact p5=0 by the companion resultant')
# Singular s in J6: if m is another Jacobi root the only remaining parameter is linear.
js=[bracket(j6,v,'.000001',300)for v in ('.06412993','.20414991','.39535039','.60464961','.79585009','.93587007')]
mins=[];ds=[]
for s in js:
 jj=divmod(j6,X-s)[0];assert abs(phi(jj,s))>A('1.48')
 for m in js:
  if 0 in s-m:continue
  k=divmod(jj,X-m)[0];a=phi(k,s);ds.append(abs(a))
  p=(X-phi(k*X,s)/nz(a))*k;q=mark(p,s);mins.append(abs(tdet(p,q,m)))
assert len(mins)==30 and min(ds)>A('.709')and min(mins)>A('2.78e-14')
print('six exceptional scales reject every non-Jacobi m; all 30 distinct Jacobi pairs have |linear coefficient|>0.709 and |terminal determinant|>2.78e-14')
cc,cv=cert(seeds[2]);s,m,a,b=cc
assert A(".96778518")<s<A(".96778520") and A(".36974836")<m<A(".36974839")
assert all(0 not in w for w in (s,j6(s),t40(s),O-m,s-m))
xs,pp,qq,_=raw(cc,False,True);p0,q0,nn,ww,(e1,e2)=pre(cc)
assert 0 not in pp[5] and all(0 not in pp(t)for t in (Z,O,s,m))
assert 0 not in qq[1] and 0 not in pp(-qq[0]/qq[1])
assert all(0 not in t for t in xs)and all(0 not in v-w for i,v in enumerate(xs)for w in xs[:i])
h=hull0(xs);mom=[sum((t**j*q0(t)/(nz(p0(t))*nz(h.derivative()(t)))for t in xs),Z)for j in range(1,6)]
lam=nz(2*mom[0]);assert all(0 in z-lam/(j+1) and abs(z-lam/(j+1))<A('1e-145')for j,z in enumerate(mom,1))
assert 0 in tdet(pp,qq,m)and e1.degree()==6 and e2.degree()==7
res=resultant(e1,e2);assert A('2.92e-31')<res<A('2.94e-31')
print('degree 360: certified real (s,m) in (0.96778518,0.96778520) x (0.36974836,0.36974839); four distinct normalized sites; next causal pair has degrees 6,7 and resultant in (2.92,2.94)e-31')
