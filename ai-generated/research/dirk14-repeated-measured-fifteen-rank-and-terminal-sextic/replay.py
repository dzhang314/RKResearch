from flint import arb as A,arb_poly as P,arb_mat as M,ctx
from math import prod
from itertools import permutations
ctx.dps=370;O,Z=A(1),A(0);X=P([Z,O])
def nz(q):assert 0 not in q,q;return q
def sole(m,b):return [v[0]for v in m.solve(M([[a]for a in b])).tolist()]
def ipt(xs,ys):return P(sole(M([[x**j for j in range(len(xs))]for x in xs]),ys))
def rt(f,z,r='.00001'):
 a=A(z)-A(r);b=A(z)+A(r);sg=f(a)>0;assert(f(a)>0 and f(b)<0)or(f(a)<0 and f(b)>0)
 for _ in range(890):
  c=((a+b)/2).mid();v=f(c)
  if 0 in v:break
  if(v>0)==sg:a=c
  else:b=c
 return a.union(b)
def syres(f,g,lo,hi):
 rows=[[f[i-j]if 0<=i-j<=lo else Z for i in range(lo+hi)]for j in range(hi)]+[[g[i-j]if 0<=i-j<=hi else Z for i in range(lo+hi)]for j in range(lo)];return M(rows).det()
ps=[P([O]),2*X-1]
for j in range(1,7):ps.append(((2*j+1)*(2*X-1)*ps[-1]-j*ps[-2])*(O/(j+1)))
lz=[rt(ps[7].derivative(),z)for z in ('.06412993','.20414991','.39535039','.60464961','.79585009','.93587007')]
s,n=lz[3],lz[1];zi=[lz[j]for j in (0,2,4,5)];p=prod((X-z for z in zi),start=P([O]));pb0=p(1-X);th=O*28/25;mu=[O]
for j in range(1,6):mu.append(mu[-1]*j/(th+j))
d=rt(P([pb0[j]*mu[j+1]for j in range(5)]),'1.03474379');pb=p(1-d*X);vs=(1-s)/d;K=P([sum((pb[k]*mu[k-j]for k in range(j+1,5)),Z)for j in range(4)])
u=(5-A(5).sqrt())/10;s3=[(1-u)*s,u*s,s];gs=[(1+A(5).sqrt())/1800*s**4,(1-A(5).sqrt())/1800*s**4,-s**4/180];q0,q1,et=sole(M([[f,f*c,p(c)]for f,c in zip(gs,s3)]),[c*p(c)for c in s3]);Q=P([q0,q1]);qb=Q(1-d*X);nz(p(-q0/nz(q1)))
zb=[(1-z)/d for z in zi];h3=ipt(zb,[-z*qb(z)/nz((z-1)*K(z))for z in zb]);hs=[rt(h3,z)for z in ('.2749091','.45653484','.70677925')]+[O]
def nums(w):
 co=[Z,-K(w)];D=pb(w)
 for j in range(1,6):co.append(w*co[-1]+D*mu[j])
 return co
def five(w):
 ms=nums(w);return M([[ms[j],mu[j],mu[j+1],ms[j+1]/(j+1)]for j in range(1,5)]).det()
def high(w,v):
 ms=nums(w)
 return M([[ms[j+2]-v*ms[j+1],ms[j+3]-v*ms[j+2],ms[j+3]/(j+3)-v*ms[j+2]/(j+2),-v**j/((j+2)*(j+3))]for j in range(4)]).det()
nodes=[A(j)/4 for j in (-3,-1,1,3)];F=ipt(nodes,[five(z)for z in nodes]);nz(F[3]);nodes=[A(j)/5 for j in range(-5,5)];G=ipt(nodes,[high(z,vs)for z in nodes])
# Taking 9 as the upper degree of G remains valid even if its actual leading coefficients vanish.
rr=syres(F,G,3,9);nz(rr);w=rt(F,'2.37727333');nz(pb(w));nz(qb(w));hs.append(w);fg=[pb(z)/nz(qb(z))for z in hs];xx=[Z]+hs+[vs];gv=[Z]+fg+[Z];cc=[1-d*z for z in hs];sites=cc+[Z,s,n,O]+zi
gap=min(abs(x-y)for i,x in enumerate(sites)for y in sites[:i]);assert gap>A('.034')
A7=M([[z**j for z in xx]for j in range(5)]+[gv,[g*z for g,z in zip(gv,xx)]]);det7=nz(A7.det());ht=nz(high(w,vs));m5=[v/pb(w)for v in nums(w)];H5=prod((X-z for z in hs),start=P([O]));mom=[sum((z**j/(f*H5.derivative()(z))for z,f in zip(hs,fg)),Z)for j in range(1,7)];sc=mom[0]/nz(m5[1]);nz(sc)
for j in range(1,7):
 e=mom[j-1]-sc*m5[j];assert 0 in e and abs(e)<A('1e-135')
print('s, n and beta scale',*[z.str(10)for z in(s,n,d)]);print('five distinct reverse rough sites',*[z.str(9)for z in hs]);print('late measured v and suffix determinant',vs.str(11),det7.str(9));print('admissible physical separation',gap.str(8))
print('degree-three clock polynomial',*[z.str(8)for z in F.coeffs()]);print('sextic-in-v constraint at this candidate',ht.str(8));print('padded 3-by-9 Sylvester resultant',rr.str(8),'(separated from zero)')
