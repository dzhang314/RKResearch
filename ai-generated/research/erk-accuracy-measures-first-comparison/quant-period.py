"""Exact long-run mean-square consistency rounding defect for rational b."""
from holdout import *
from sympy import n_order
from math import lcm
B=Path(__file__).resolve().parent
def pow2(n):return F(2**n) if n>=0 else F(1,2**(-n))
def exponent(x):
    x=abs(x);e=x.numerator.bit_length()-x.denominator.bit_length()
    return e-1 if x<pow2(e) else e
def data(b):
    arr=[]
    for x in b:
        if not x:continue
        e=exponent(x);a=x/pow2(e+1)
        d=a.denominator
        dodd=d//(d&-d)
        if dodd==1:continue # exact for all sufficiently large q
        shift=(d&-d).bit_length()-1
        # for q>=shift, fractional part of 2^q * a is r/dodd.
        r0=a.numerator*pow(pow(2,shift,dodd),-1,dodd)%dodd
        arr.append((dodd,r0,pow2(e+1)))
    period=lcm(*(int(n_order(2,d)) for d,r,k in arr))
    return arr,period
def exact_mean_square(b,cap=20000000):
    arr,L=data(b)
    if L>cap:return L,None
    # use integer common denominator of scaled errors
    common=lcm(*(d*k.denominator for d,r,k in arr));rows=[(d,r,common*k.numerator//(d*k.denominator)) for d,r,k in arr]
    total=0
    for _ in range(L):
        z=0;new=[]
        for d,r,k in rows:
            z+=((d-r) if 2*r>d else -r)*k
            new.append((d,2*r%d,k))
        total+=z*z;rows=new
    return L,F(total,L*common*common)
def main():
    out={}
    for m,tab in methods.items():
        L,mean=exact_mean_square(tab[1]);out[m]={'periodUpper':L,'meanSquare':str(mean) if mean is not None else None,'rms':math.sqrt(float(mean)) if mean is not None else None}
        print(m,L,out[m]['rms'],flush=True)
    (B/'quant-period-results.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':main()
