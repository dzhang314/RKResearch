"""Independent undivided covector and Hermite checks in physical clock coordinates."""
from bound import solve,nz
from physical import plus,sc,mul,v,J,dot,cc,eq,ball
from flint import arb,arb_mat
def nod(roots):
 r=[arb(1)]
 for s in roots:r=mul(r,[-s,arb(1)])
 return r
def cross(p,q):return [p[(i+1)%3]*q[(i+2)%3]-p[(i+2)%3]*q[(i+1)%3]for i in range(3)]
def proj():
  xx,s=solve();rho,x0,y0,h,sig=xx
  o,a,b,x,y,h=s['old']
  J5=[arb(-1)/132,arb(5)/33,arb(-10)/11,arb(25)/11,arb(-5)/2,arb(1)]
  S=nod([o,a,b]); card=nod([a,b,x]);card=sc(card,1/nz(y*v(card,y)))
  basis=[[arb(0)]*j+S for j in range(3)]
  avg=lambda p:[c/(i+1)for i,c in enumerate(p)]
  Iprod=s['ip'];cr=mul([-h,arb(1)],s['V']);dv=s['DV']
  G=[Iprod(avg(p),cr)for p in basis];H=[Iprod(avg(p),dv)for p in basis]
  g=nz(Iprod(card,cr));h1=Iprod(card,dv);xi=[v(p,x)for p in basis]
  M=plus(sc(H,g),sc(G,-h1))
  lam=[v(p,a*s['f'])-s['W']*v(p,a*s['B0']) for p in basis]
  cc(dot(xi,cross(G,H)))
  for e in cross(M,lam):cc(e)
  nz(M[0]);nz(cross(M,xi)[0]);rn=cross(lam,xi);nz(rn[0])
  U=cross(lam,rn);ta=dot(G,U)/nz(g*dot(xi,U))
  cc(ta-rho*s['tap'])
  P=arb_mat([[J(p,c)for p in basis]for c in (a,b,x)]).solve(arb_mat([[-c*v(J5,c)]for c in (a,b,x)]))
  coeff=[P[i,0]for i in range(3)]
  src=plus(plus(sc(basis[0],coeff[0]),sc(basis[1],coeff[1])),sc(basis[2],coeff[2]))
  eq(src,[v0/rho**i for i,v0 in enumerate(s['star'])])
  cc(dot(coeff,M));cc(J(src,y)+y*v(J5,y)-ta*v(src,x))
  for p,A,F in [(s['Px'],s['Lx'],s['source0']),(s['Py'],s['Ly'],s['source1'])]:
    pc=[c/rho**i for i,c in enumerate(p)]
    whole=plus(avg(pc),sc(card,-ta*v(pc,x)))
    cc(Iprod(plus(A,sc(whole,-1)),cr));cc(Iprod(plus(A,sc(whole,-1)),dv))
  print("Opening covector and physical x evaluation independent; two marked columns reconstruct the original x-to-y tap.")
  print("Original three Hermite targets reproduce P* including both donor values and the fourth y target.")
if __name__=='__main__':proj()
