"""Entire clock cap certificate; true determinant degrees, both split embeddings, both primes."""
from conjugate_bounds import *
from residue_regular import pres
def vertical(z):
 g=Z([])
 for w in dz(z):g=g.gcd(w)
 assert g.degree()==0
def allcaps(p):
 V=int(sqrt_mod(2,p));out=[]
 for i,v in ((2,V),(2,-V),(4,0),(5,0)):
  g0=pres(i,p,v);out.append(g0.degree())
 print('complete arithmetic common-projection pair upper bounds',p,out,'labelled tableau cap per literal sign',6*sum(out),flush=True);assert out==[11741,11741,10758,10090];return out
def main():
 G=save_pair(0);F2,N2=norm_front();planes=[(N2,61976),(placement(4)[-1],29984),(placement(5)[-1],27562)]
 vertical(G)
 for q,n in planes:
  vertical(q);ub=total(dz(q),dz(G),k=125);assert ub==n
 for p in (65537,65521):
  V=int(sqrt_mod(2,p));v2=[modproj(F2,G,p,v,'arithEarlySixth2').degree() for v in (V,-V)];assert v2==[30988,30988]
  for i,deg in ((4,29984),(5,27562)):assert modproj(placement(i)[-1],G,p,0,'arithEarlySixth'+str(i)).degree()==deg
  allcaps(p)
if __name__=='__main__':main()
