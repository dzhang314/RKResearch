from ingress import *
lane=sys.argv[1] if len(sys.argv)>1 else None
tbl=[]
def gate(K,W,g,beta,a,b,s,y,v,nB,hh,G0=None,F0=None):
 Z=W.gen();x=1-g;c=x-g*Z;d=x-2*g*Z;H=W([hh[i]/g**i for i in range(5)]);k=1+2*Z-Z**2;h=-2+Z+4*Z**2-Z**3;j=2+3*Z-12*Z**2+4*Z**3
 # Raw affine-line condition at the third, equally spaced clock; no terminal read comparison.
 ff,rd=divmod(h*H(d)+2*j*H(c)-k*j*H(x),Z**2);assert rd.is_zero() and ff.degree()==5
 Y=(1-beta)/g;mom=[Y-1,Y*Y/2-Y,Y**3/3-Y*Y];tags=[W.one(),1+Z,1+2*Z];vals=[h,h*k,-k*j]
 # Common 2 z^2 times the Lagrange polynomials for three genuine donors.
 gr=W.zero()
 for i,va in enumerate(vals):
  e,f=[t for j,t in enumerate(tags) if j!=i];gr+=[1,-2,1][i]*va*(mom[2]-(e+f)*mom[1]+(e*f)*mom[0])
 G,rem=divmod(gr,2*Z**2);assert rem.is_zero() and G.degree()==3
 D=ff.gcd(G)
 if D.degree()==0:tbl.append((K.degree(),0,-1));return 0
 assert D.degree()==1;u=-D[0]/D[1];xs=[g*t for t in (a,b,s,y,v)]+[x,x-g*u,x-2*g*u];N=prod((Z-t for t in xs),start=W.one());assert N.degree()==8
 # Direct coefficient convolution of each divided difference for the scaled signed functional.
 hr=H(beta);m=sum((t/(i+1) for i,t in enumerate(H.coeffs())),K(0));assert not hr.is_zero() and not m.is_zero() and m==nB
 def divided(P):return W([sum((P[i]*(hr/(i-j)-m*beta**(i-j-1)) for i in range(j+1,P.degree()+1)),K(0)) for j in range(P.degree())])
 L=H*divided(N)-N*divided(H);assert L.degree()==3 and not L[2].is_zero() and not L[3].is_zero();tbl.append((K.degree(),1,L.degree()));return 1
def head(K,W,g,r,a,b,s,y,t,D,RA,RT,DL,nB,hh):
 from literal_sixth import literal_sixth
 v=literal_sixth(K,W,g,r,a,b,s,y,t,D,RA,RT,DL,nB,hh);return gate(K,W,g,r,a,b,s,y,v,nB,hh)
if __name__=='__main__':
 if lane:
  ingress(lane,head,gate);print('independent literal three-donor interpolation and actual full signed divided difference',lane,sorted(Counter(tbl).items()),flush=True)
 else:
  import subprocess
  for s in ('J','D','R'):subprocess.run([sys.executable,'-Bu',str(Path(__file__).resolve()),s],check=True)
