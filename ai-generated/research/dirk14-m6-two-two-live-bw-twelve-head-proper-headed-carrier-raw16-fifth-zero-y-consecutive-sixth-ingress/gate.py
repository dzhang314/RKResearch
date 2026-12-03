"""Exact signed controls for the local sixth and its two-primitive identity."""
from fractions import Fraction as F
from itertools import product
import sys

def mv(A,v):
    return [sum(x*y for x,y in zip(row,v)) for row in A]

def K(T,Z,p):
    a=mv(T,p)
    b=mv(T,[x*y for x,y in zip(Z,p)])
    c=mv(T,a)
    return [x*y-v-u for x,y,v,u in zip(Z,a,b,c)]

def times(p,r):
    n=[F(0)]*(len(p)+len(r)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(r):
            n[i+j]+=a*b
    return n

def it(p):
    return [0]+[F(a)/(i+1) for i,a in enumerate(p)]

def ev(p,x):
    z=0
    for a in reversed(p):
        z=z*x+a
    return z

def main():
    direct=sys.argv[1]=="direct"
    n=0
    for x,y,u,w,z,h,S in product(map(F,(-2,2)),map(F,(-3,F(1,3))),map(F,(3,5)),
                                    map(F,(-2,F(1,2))),map(F,(-7,7)),map(F,(0,-3)),map(F,(5,-1))):
        v=u+w*(u-y)
        if len(set((0,1,x,y,u,v,z)))!=7:
            continue
        delta=w*(u-y)/(1+w)
        p3=lambda z:z*(z-1)*(z-x)
        p4=lambda z:(z-y)*p3(z)
        p5=lambda z:(z-u)*p4(z)
        p6=lambda z:(z-v)*p5(z)
        a,b,c=F(2),F(-4),F(7)
        S3=a+b+c+h*p3(z)
        S4=(u-y)*b+(v-y)*c+h*p4(z)
        S5=(v-u)*(v-y)*c+h*p5(z)
        sigma=S/p3(v)
        k3=(z-y-h)*S3-(1+w)*S4+w*h*p4(z)+(w*(v-y)-sigma)*c
        k4=(z-u-delta-h)*S4-(z-u-delta)*h*p4(z)-(delta*w*(v-y)+(u-y)*sigma)*c
        k5=(z-v)*(v-u)*(v-y)*c-h*S5
        P=[F(0),F(1)]
        for e in (F(1),y,u,v):
            P=times(P,[-e,F(1)])
        P6=times(P,[-x,F(1)])
        if direct:
            by,bu,bv,bz=F(2),F(-3),F(5),F(-7)
            T=[[0,0,0,0],
               [bu*(w*p4(u)-delta*p3(u))/(by*p3(y)),delta,0,0],
               [0,bv*S/(bu*p3(u)),0,0],
               [bz*a/(by*p3(y)),bz*b/(bu*p3(u)),bz*c/(bv*p3(v)),h]]
            def measure(p):
                return K(T,(y,u,v,z),[a*p(t) for a,t in zip((by,bu,bv,bz),(y,u,v,z))])[-1]/bz
            assert (measure(p3),measure(p4),measure(p5))==(k3,k4,k5)
            lhs=it(P6)
            rhs=times(it(P),[-x,F(1)])
            zz=it(it(P))
            assert all(a-b==-c for a,b,c in zip(lhs,rhs,zz))
        else:
            assert k3==(z-y)*a+(z-v)*b+(z-v-sigma)*c-h*S3
            assert k4==(z-u-delta)*(u-y)*b+(z-v)*(v-y)*c-(u-y)*sigma*c-h*S4
            assert k5==(z-v)*(S5-h*p5(z))-h*S5
            assert ev(it(P6),z)-(z-x)*ev(it(P),z)==-ev(it(it(P)),z)
        assert k5==(z-v)*S5-h*(S5+p6(z))
        n+=1
    print(f"{n} signed rational controls of the three physical sixth commutators and the anchored carrier primitive.")
    print("New exterior raw12 only under the original two fifth zeros; no sixth-diagonal or stage bound claim.")

if __name__=="__main__":
    main()
