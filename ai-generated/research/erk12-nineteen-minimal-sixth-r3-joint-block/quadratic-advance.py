"""Exact reductions for the four- and five-score obstructions. Python 3.10+."""
from itertools import combinations
from math import comb
from fractions import Fraction

def trim(f):
    while f and f[-1]==0:f.pop()
    return f

def gcd(f,g,p):
    while g:
        inv=pow(g[-1],-1,p)
        while len(f)>=len(g):
            r=f[-1]*inv%p;s=len(f)-len(g)
            for i,y in enumerate(g):f[s+i]=(f[s+i]-r*y)%p
            trim(f)
        f,g=g,f
    return [x*pow(f[-1],-1,p)%p for x in f]

def interpolate(pts,p):
    """Newton interpolation on distinct first coordinates."""
    a=[v for t,v in pts];z=[t for t,v in pts]
    for n in range(1,len(z)):
        for j in range(len(z)-1,n-1,-1):
            a[j]=(a[j]-a[j-1])*pow(z[j]-z[j-n],-1,p)%p
    f=[a[-1]]
    for i in range(len(z)-2,-1,-1):
        f=[(x-z[i]*y)%p for x,y in zip([a[i]]+f,f+[0])]
    return trim(f)

def R(a,b,c):
    u=a+b+c;v=a*b+a*c+b*c;w=a*b*c
    return u*v*v-12*u*u*w+27*v*w

def two(a,b,c,d):
    u=a+b;v=a*b
    gamma=(-4*u*v*v*c+14*v*(u*u-2*v)*c*c-10*u*v*c**3)+(
      2*u*v*v+(-15*u*u*v+48*v*v)*c+(3*u**3-18*u*v)*c*c+
      (-5*u*u+40*v)*c**3)*d+(
      2*u*u*v-12*v*v+(-2*u**3+18*u*v)*c+(4*u*u-32*v)*c*c)*d*d
    lam=(2*u*v*v-4*v*(u*u-2*v)*c+2*u*v*c*c)+(
      3*u*u*v-16*v*v+(-u**3+8*u*v)*c+(u*u-8*v)*c*c)*d
    return gamma,lam

def identity_test(a,b,c,d):
    """Verify all three reductions exactly at a rational tuple."""
    def J(f,t):
        return sum(Fraction(y*t**(i+1),i+1) for i,y in enumerate(f))
    g=[a*b,-a-b,1];h=[-a*b*c,a*b+b*c+a*c,-a-b-c,1]
    def det(i,j):
        return J(g,i)*J([0]+g,j)-J([0]+g,i)*J(g,j)
    ra=(a-b)*det(c,b)/((c-b)*det(a,b))
    rb=(b-a)*det(a,c)/((c-a)*det(a,b))
    L=((d-b)*ra*J(h,a)-(d-a)*rb*J(h,b))/(a-b)
    Q=sum((d-j)*(d-k)*v*J([0]+h,i)/((i-j)*(i-k))
          for i,j,k,v in [(a,b,c,ra),(b,c,a,rb),(c,a,b,1)])
    D=L*J([0]+h,d)-Q*J(h,d)
    A=ra*a*(a-b)*(a-c)*(a-d)
    B=rb*b*(b-a)*(b-c)*(b-d)
    C=c*(c-a)*(c-b)*(c-d)
    E=(c-b)*A+(a-c)*B-(a-b)*C
    F=sum((j-i)*J(h,i)*J(h,j)*J([0]+h,k)
          for i,j,k in [(a,b,c),(b,c,a),(c,a,b)])
    gamma,lam=two(a,b,c,d)
    assert 120*(a-b)**2*D==gamma*c*d*(d-a)*(d-b)*(d-c)
    assert a*b*(a-b)*E==lam*c*(a-c)*(b-c)
    assert -1440*F==R(a,b,c)*(a*b*c)**2*(a-b)*(a-c)*(b-c)

def identities():
    # Common denominator (a-b)(a-c)^2(b-c)^2 det(a,b), degree 12.
    # The cleared homogeneous equations have degrees <=23. Set a=1;
    # this translated integer simplex is unisolvent by finite differences.
    for i in range(24):
        for j in range(24-i):
            for k in range(24-i-j):
                identity_test(1,2+i,26+j,50+k)

def elimination():
    # Resultant: total degree 14 in a,b,c after eliminating d.
    # After clearing denominators by U^2 and U^3: degrees 9 and 11.
    # Set a=1; consecutive integer grids suffice for exact verification.
    for b in range(2,17):
        U=1-6*b+b*b
        T=5-22*b+5*b*b
        h=Fraction(-2*b*(1+b),U)
        assert R(1,b,h)*U**3==b*b*(1-b)**2*(1+b)*T*T
        for d in (0,1):
            assert two(1,b,h,d)[1]*U==b*(1-b)**2*T*(d-h)
        for c in range(17,32):
            K=U*c+2*b*(1+b)
            g0,l0=two(1,b,c,0)
            gp,lp=two(1,b,c,1)
            gm,_=two(1,b,c,-1)
            g1=(gp-gm)//2
            g2=gp-g0-g1
            l1=lp-l0
            assert g0*l1**2-g1*l1*l0+g2*l0**2==2*b*(1-b)**2*(b-c)*(c-1)*K*R(1,b,c)


def radau_test():
    # Remainder modulo 35 X^3 - 45 X^2 + 15 X - 1, evaluated
    # at the possible fourth score d, with parameter reduced modulo 17.
    p=17
    def column(n,d):
        y=[comb(n,j)*comb(n+1+j,j)*(-d)**j % p for j in range(n+1)]
        for k in range(n,2,-1):
            scale=y[k]*pow(35,-1,p)
            for i,v in enumerate([1,-15,45]):
                y[k-3+i]=(y[k-3+i]+scale*v)%p
        return [y[j]*pow(d,-j,p)%p for j in range(3)]
    pts=[[],[]]
    for d in range(1,p):
        a,b=column(5,d),column(6,d)
        for j in (1,2):
            pts[j-1].append((d,(a[0]*b[j]-b[0]*a[j])%p))
    f,g=[interpolate(v,p) for v in pts]
    print('two Radau minors modulo 17 (low to high):',f,g)
    assert len(f)==11 and len(g)==10 and gcd(f[:],g[:],p)==[1]

def main():
    identities()
    elimination()
    radau_test()
    roots=[x for x in range(1,131) if not (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%131]
    assert roots==[21,41,66,91,111]
    assert all(R(*z)%131 for z in combinations(roots+[1],3))
    print('factor identities, 20 unit triples and Radau gcd: passed')

if __name__=='__main__':
    main()
