"""Exact clock system of the Curtis18-stage p10 formula family."""
from reconstruct12 import *
def clock_cur(z):
 base,x=lobatto(10);f=F(base.r)
 # c11=x3 has support {0,c7,3*c7/4,x1,x2}; integrate
 # x(x-c7)(x-3*c7/4)(x-x1)(x-x2) exactly to obtain c7.
 U=(f.zero,f.one)
 U=f.pmul(U,(f.neg(x[1]),f.one));U=f.pmul(U,(f.neg(x[2]),f.one))
 I=[f.pint((f.zero,)*k+U,f.zero,x[3])for k in range(3)]
 a,b,c=f.scale(I[0],Q(3,4)),f.scale(I[1],Q(-7,4)),I[2]
 disc=f.sub(f.mul(b,b),f.scale(f.mul(a,c),4));D=G.lcm(*(Q(v).denominator for v in disc));N=tuple(int(v*D*D)for v in disc)
 r=Algebra([*base.r.names,'w','u'],[*base.r.squares,N,[6]+[0]*15]);g=F(r)
 A,B,C=[lift(v,32)for v in (a,b,c)];V=g.scale(r.generators['w'],Q(1,D))
 roots=[g.div(g.add(g.neg(B),g.scale(V,sgn)),g.scale(A,2))for sgn in (-1,1)]
 ctx.prec=256;basis=r.arb_basis()
 s0=Q(z['c'][7]);c7=min(roots,key=lambda v:float(abs(r.evaluate(v,basis)-arb(fmpq(str(s0)))).upper()))
 assert g.add(g.add(g.mul(A,g.power(c7,2)),g.mul(B,c7)),C)==g.zero
 c5=g.mul(c7,g.scale(g.add(g.c(6),r.generators['u']),Q(1,10)))
 c6=g.mul(c7,g.scale(g.sub(g.c(6),r.generators['u']),Q(1,10)))
 c1=g.scale(c5,Q(2,9));c2=c1;c3=g.scale(c1,Q(3,2));c4=g.scale(c1,Q(15,4));c8=g.scale(c7,Q(3,4));x=tuple(lift(v,32)for v in x)
 c=(g.zero,c1,c2,c3,c4,c5,c6,c7,c8,x[1],x[2],x[3],x[1],x[4],x[2],x[3],x[4],g.one)
 b=[g.zero]*18;qw=tuple(g.pint(v,g.zero,g.one)for v in g.cardinal(x))
 for i,j,q in ((0,0,1),(11,3,Q(1,2)),(12,1,1),(13,4,Q(1,2)),(14,2,1),(15,3,Q(1,2)),(16,4,Q(1,2)),(17,5,1)):b[i]=g.scale(qw[j],q)
 b=tuple(b);assert all(g.dot(b,[g.power(x,k)for x in c])==g.c(Q(1,k+1))for k in range(10))
 return g,c,b
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--parse',type=Path);a=ap.parse_args()
 if a.parse:dump('source-decimals-curtis.json',parse12(a.parse,'Curtis10',18))
 z=json.load(open('source-decimals-curtis.json'));f,c,b=clock_cur(z)
 dc=discrepancy(f,c,list(map(Q,z['c'])));db=discrepancy(f,b,list(map(Q,z['b'])))
 assert max(dc,db)<1e-75
 print('exact Curtis clock/weight discrepancies',dc,db,'dimension',f.d)
