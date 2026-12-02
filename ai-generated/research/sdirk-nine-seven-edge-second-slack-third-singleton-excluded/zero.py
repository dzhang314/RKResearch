"""Univariate original Q calculation and exact symbolic checks of the zero-beta rank proof."""
from flint import fmpq_poly as P,fmpq as Q,fmpq_mpoly_ctx as C
from math import comb,factorial
from pathlib import Path
import json
D=P(json.loads((Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates/candidate-data.json').read_text())['D']);q=P([0,1]);T=7*q+2
def mu(j):return sum((Q((-1)**(j-i+4-l)*comb(j,i)*comb(4,l)*factorial(i),factorial(i+l+1))*T**(i+l) for i in range(j+1)for l in range(5)),P([]))
poly=[P([-1]),P([-2]),P([1])]
for h in(2*q,3*q):
 new=[P([])]*(len(poly)+1)
 for i,s in enumerate(poly):new[i]-=h*s;new[i+1]+=s
 poly=new
raw=sum((s*mu(i)for i,s in enumerate(poly)),P([]));g,v,_=raw.xgcd(D);assert g==P([1])and (raw*v)%D==P([1]);assert q.gcd(D)==P([1])
print('exact quartic times bN^4 functional, numerator/denominator',list(map(int,raw.numer())),int(raw.denom()),'degree',raw.degree(),'gcd D=1')
# Independent symbolic on-third witness with formal row sums A(u)+B(v), a+b solving the
# second moment, S the unique immediate height-two tap.
F=C.get(('x','t','S'));x,t,S=F.gens();p=lambda x:(1+2*x-x*x)/2
r=lambda h:(2-h/2)*(-p(h))
Y=-p(x);Y2=-p(t);sumfirst=((x-4)*Y+S*(Y2-2*t*t+4*t))/2
assert -(sumfirst+S)-r(x)==3*S*Y2/2
print('universal interpolation residual = (3/2)S*Y_t; S and Y_t physical nonzero')
