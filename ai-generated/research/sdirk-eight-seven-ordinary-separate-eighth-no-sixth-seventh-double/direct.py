"""Independent signed seven-site fixture for every ordinary double; not a tableau or order witness."""
from fractions import Fraction as F
def prod(x):
 o=1
 for a in x:o*=a
 return o
def mask(x,pe,skip=None):return prod(x-z for j,z in enumerate(pe) if j!=skip)
def main():
 pe=[F(i,6) for i in range(7)];b=[F(i,840) for i in (41,216,27,272,27,216,41)];assert all(sum(m*e**k for e,m in zip(pe,b))==F(1,k+1) for k in range(8));V=lambda x:2*x-3;l4=lambda x:x**4-2*x**3+F(9,7)*x*x-F(2,7)*x+F(1,70);ds=[mask(z,pe,j) for j,z in enumerate(pe)];h=[V(e)/(m*g) for e,m,g in zip(pe,b,ds)]
 for j,d in enumerate(pe):
  inds=[i for i in range(7) if i!=j];es=[pe[i] for i in inds]+[d,d];ms=[b[i] for i in inds]+[2*b[j],-b[j]];hh=[h[i] for i in inds]+[7+d,2*(7+d)-h[j]];assert hh[-1]!=hh[-2];assert all(sum(m*e**k*q for m,e,q in zip(ms,es,hh))==0 for k in range(5));assert mask(d,pe)==0
  for e,m,q in zip(es,ms,hh):
   W=sum(mu*prod(x-w for w in es[:k]+es[k+1:]) for x,mu in zip(pe,b) for k in [es.index(e)])
   T=(e-d)*V(e);R=-l4(e)*W;assert q*W==T and q*R==-l4(e)*T
   if e==d:assert W==R==T==0
  # All known heads and the quadratic complement with a repeated root multiply back, with signs and multiplicities.
  for z in (F(-1,7),F(9,13),F(6,5)):assert prod(z-e for e in es)==mask(z,[pe[i] for i in inds])*(z-d)**2
 print('seven rational double locations with opposite individual weights and distinct amplitudes: whole signed reads and repeated missing quadratic verified')
if __name__=='__main__':main()
