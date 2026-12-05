#!/usr/bin/env python3
"""Single binary product: exact residue-phase limits under uniform input mantissas."""
from fractions import Fraction as F
import math
from stochastic import Q,near
def dyadic(m):
    L=1<<(m.bit_length()-1);assert m&1
    S=F(L,m)-F(2*L*L+1,3*m*m)
    R=F(0)if m==1 else F(L,2*m)-F(L*L-1,3*m*m)
    return S,R
def integral_b2(slope,shift,a,b):
    # Integrate periodic Bernoulli B2(frac(slope*y+shift))/y².
    if not slope:
        w=shift-math.floor(shift)
        return float(w*w-w+F(1,6))*float(1/a-1/b)
    A=slope*a+shift;B=slope*b+shift;m=min(A,B);M=max(A,B)
    knots=[a,b]+[(F(j)-shift)/slope for j in range(math.floor(m)+1,math.ceil(M)) if a<(F(j)-shift)/slope<b]
    knots.sort();out=0.
    for u,v in zip(knots,knots[1:]):
        k=math.floor(slope*(u+v)/2+shift);c=shift-k
        out+=float(slope*slope*(v-u))+float(slope*(2*c-1))*math.log(float(v/u))+float((c*c-c+F(1,6))*(1/u-1/v))
    return out
def limit(beta,eps):
    # beta is coefficient scaled to [1,2); eps = round(N beta)-N beta.
    S=R=0.
    for j,(a,b)in enumerate(((F(1),2/beta),(2/beta,F(2)))):
        if a==b:continue
        r=beta/(1<<j);d=r.denominator;m=F(d)*eps/(1<<j);c=F(4*(1<<(2*j)),1)/(beta*beta);base=float(1/a-1/b)
        S+=float(c)*(base/6-integral_b2(m,F(0),a,b)/(d*d))
        R+=float(c)*(base/12+integral_b2(m,F(d,2),a,b)/(d*d))
    return S,R
def finite(beta,q):
    N=1<<(q-1);m=round(beta*N);eps=m-beta*N;ft=Q(m,N);u=Q(1,1<<q)
    sr=rne=0.
    for k in range(N,2*N):
        x=ft*Q(k,N);lo,hi,p=near(x,q);den=(u*x)**2
        sr+=float((x-lo)*(hi-x)/den);rne+=float(min((x-lo)**2,(hi-x)**2)/den)
    return sr/N,rne/N,eps
def main():
    print('Dyadic exact limits (odd coefficient significand, power-of-two scale irrelevant)')
    for m in (1,3,5,7,9,11,17,43,85,129):
        L=1<<(m.bit_length()-1);b=F(m,L);S,R=dyadic(m);a,c=limit(b,F(0));assert abs(float(S)-a)<1e-14 and abs(float(R)-c)<1e-14
        sr,rne,eps=finite(b,14);assert not eps
        # Sampled finite averages converge to the exact formulas.
        assert max(abs(sr-a),abs(rne-c))<2*L/(1<<13)
        print(m,'limit',str(S),str(R),'q14',round(sr,8),round(rne,8),'errors',round(abs(sr-a),8),round(abs(rne-c),8))
    print('Rational coefficients (round coefficients first, compare product roundoff only)')
    for b in (F(4,3),F(8,5),F(10,7),F(17,13),F(19,11)):
        phases={}
        for q in range(10,16):
            sr,rne,eps=finite(b,q);S,R=limit(b,eps)
            er=max(abs(sr-S),abs(rne-R));assert er<.018
            phases[abs(eps)]=(S,R,er,q)
        print(str(b),{str(k):tuple(round(x,8)if isinstance(x,float)else x for x in v)for k,v in sorted(phases.items())})
if __name__=='__main__':main()
