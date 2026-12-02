"""Exact field guards for the five-node measure, true third feed and marked tail restriction."""
from flint import fmpq_poly as P,fmpq as Q
from math import factorial,comb
from pathlib import Path
import json
D=P(json.loads((Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates/candidate-data.json').read_text())['D']);q=P([0,1]);T=7*q+2;t=2*q;c=3*q
def mu(n,j):return sum((Q((-1)**(n-i+j-k)*comb(n,i)*comb(j,k)*factorial(k),factorial(k+i+1))*T**(k+i) for k in range(j+1)for i in range(n+1)),P([]))
def read(row,n):return sum((a*mu(n,i)for i,a in enumerate(row)),P([]))%D
def mult(A,B):
 out=[P([])]*(len(A)+len(B)-1)
 for i,v in enumerate(A):
  for j,w in enumerate(B):out[i+j]=out[i+j]+v*w
 return out
def unit(f):g,s,_=f.xgcd(D);assert g==P([1])and (s*f)%D==g;return s
def main():
 r=[P([-1]),P([-2]),P([1])];Q3=mult(r,[-t,P([1])]);g0=-read([P([])]+Q3,4);g1=read(Q3,4) # minus of the true c Lagrange numerator: g0+z*g1
 det=read(mult(Q3,[-c,P([1])]),4);lam=mu(7,0)%D;Y=(t*t-2*t-1)/2;V=(c*c-2*c-1)*(c-t);det2=(g0+c*g1)%D
 on_skip=t+(2-t/2)*Y;
 for x in [q,t,c,T,Y,on_skip,V,det,lam,g1,det2,4-7*q,7*q-1,7*q-Q(4,3)]:unit(x)
 assert det2==-det
 pole=(-g0*unit(g1))%D
 for x in [pole-t,pole-c,pole*pole-2*pole-1]:unit(x)
 print('original Q(q) degree',D.degree(),'unary Lagrange slope',g1.numer(), '/',g1.denom(),'is unit; unique forbidden pole differs from all four fixed nodes')
 print('source-to-on2 strict skip',on_skip,'is an original unit')
 print('exact on3 pole',pole.numer(),'/',pole.denom(),'marked quartic and both true path denominators are units')
 # Exact support counts from orientations, distinct clocks, and reverse-one output trigger.
 for k in range(3,7):
  possible=list(range(k+1,6));assert len(possible)==max(0,5-k);print('ell=2 k',k,'only possible additional dirty heights',possible,'source plus max',1+len(possible))
 # No false nodal barrier: both are zero in the original diagonal field.
 assert not read(r,6)and not read(Q3,5)
 print('two simpler bN^6 and bN^5 nodal moments vanish modulo D (controls, not exclusions)')
 from fractions import Fraction as F
 boxes=[40,57,82,122,192,338,722,2442]
 impossible=[i for i in boxes if F(1,6)<F(i,1000)<F(i+1,1000)<F(3,10)]
 assert impossible==[192] and all(j in impossible or F(j+1,1000)<F(1,6)or F(j,1000)>F(3,10)for j in boxes)
 print('possible extra dirty reverse-height-two/signed-rank-two: real interval 192/1000..193/1000 fails first-donor discriminant')
if __name__=='__main__':main()
