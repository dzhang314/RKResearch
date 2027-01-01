"""Independent storage-only counterexamples and clock-rescaling checks."""
from fractions import Fraction as Q
from struct import pack, unpack
import mpmath as mp

def rne(x, q):
    """Exact nearest-even binary rounding, no exponent range restrictions."""
    if not x:
        return Q(0)
    if x < 0:
        return -rne(-x, q)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**k:
        k -= 1
    step = Q(2)**(k-q+1)
    return round(x/step)*step

def tableau(c, q=24):
    b2 = 1/(2*c)
    return tuple(rne(z,q) for z in (c,1-b2,b2))

def solve_external(c,b1,b2,N,f,initial=Q(0)):
    h = Q(1,N)
    y = initial
    for j in range(N):
        t = j*h
        k1 = f(t,y)
        k2 = f(t+h*c,y+h*c*k1)
        y += h*(b1*k1+b2*k2)
    return y

def solve_integrated_clock(c,b1,b2,N,f):
    h = Q(1,N)
    t,y = Q(0),Q(0)
    for _ in range(N):
        k1 = f(t,y)
        k2 = f(t+h*c,y+h*c*k1)
        t += h*(b1+b2)
        y += h*(b1*k1+b2*k2)
    return t,y

def solve_rescaled_clock(c,b1,b2,N,f):
    alpha = b1+b2
    H = alpha/N
    c,b1,b2 = c/alpha,b1/alpha,b2/alpha
    y = Q(0)
    for j in range(N):
        t = j*H
        k1 = f(t,y)
        k2 = f(t+H*c,y+H*c*k1)
        y += H*(b1*k1+b2*k2)
    return N*H,y

def damped_check():
    with mp.workdps(50):
        for delta in (mp.mpf(1)/8,mp.mpf(1)/32,mp.mpf(1)/128,
                      -mp.mpf(1)/8):
            alpha = 1+delta
            p = lambda t:t*(1-t)
            exact = -delta**2*(alpha-2+(alpha+2)*mp.exp(-alpha))/alpha**3
            integral = -delta**2*mp.quad(lambda t:mp.exp(-alpha*(1-t))*p(t),[0,1])
            assert abs(exact-integral)<mp.mpf("1e-48")
            f = lambda t,e: -alpha*e+delta*(1-t-t*t)
            N=2048; h=mp.mpf(1)/N; y=mp.mpf(0)
            for j in range(N):
                t=j*h
                a=f(t,y); b=f(t+h/2,y+h*a/2)
                c=f(t+h/2,y+h*b/2); d=f(t+h,y+h*c)
                y += h*(a+2*b+2*c+d)/6
            assert abs((y-exact)/exact)<mp.mpf("1.3e-12")
            print("damped",mp.nstr(delta,8),"relative replay error",mp.nstr(abs((y-exact)/exact),8))

def main():
    clock_checks=forcing_checks=0
    endpoints=[]
    for c in (Q(3,5),Q(6,7)):
        orig=(c,1-1/(2*c),1/(2*c))
        a,b1,b2=tableau(c)
        assert (a,b1,b2)==tuple(Q(unpack("f",pack("f",float(z)))[0]) for z in orig)
        alpha=b1+b2; beta=b2*a
        print("stored",c,a,b1,b2)
        endpoints.append((alpha-1,beta-alpha/2,beta-Q(1,2)))
        for N in (1,2,3,7,16,64):
            for first in (b1,1-b2):
                s=first+b2
                assert solve_external(a,first,b2,N,lambda t,y:Q(1))-1==s-1
                assert solve_external(a,first,b2,N,lambda t,y:t-Q(1,2))==(beta-s/2)/N
                forcing_checks+=2
                for f in (lambda t,y:1+t*y+t*t,lambda t,y:1-y):
                    assert solve_integrated_clock(a,first,b2,N,f)==solve_rescaled_clock(a,first,b2,N,f)
                    clock_checks+=1
    assert endpoints==[(Q(-1,2**26),Q(2167057,2**47),Q(1118481,2**47)),
                       (Q(-1,2**25),Q(798915,2**48),Q(-3395389,2**48))]
    print("constant winner",abs(endpoints[1][0]/endpoints[0][0]))
    print("centered winner",float(abs(endpoints[0][1]/endpoints[1][1])))
    print("anchor worsens",float(abs(endpoints[1][2]/endpoints[1][1])))
    print(forcing_checks,"forcing and",clock_checks,"clock controls passed")
    damped_check()

if __name__=="__main__":
    main()
