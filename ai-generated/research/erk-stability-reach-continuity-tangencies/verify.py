#!/usr/bin/env python3
"""Exact rational replay of tangency obstructions and actual binary RNE examples."""
import argparse,hashlib,json,math
from fractions import Fraction as Q
from pathlib import Path
def trim(a):
    a=list(a)
    while len(a)>1 and not a[-1]:a.pop()
    return a
def add(a,b):
    return trim([(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
def scale(a,x):return trim([Q(x)*v for v in a])
def mul(a,b,cap=None):
    n=len(a)+len(b)-1
    if cap is not None:n=min(n,cap+1)
    z=[Q(0)]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b[:max(0,n-i)]):z[i+j]+=x*y
    return trim(z)
def power(a,k):
    v=[Q(1)]
    for _ in range(k):v=mul(v,a)
    return v
def pad(a,n):return list(a)+[Q(0)]*max(0,n-len(a))
def at(a,x):return sum(c*x**i for i,c in enumerate(a))
def imagpair(a,y):
    return at([(-1)**i*c for i,c in enumerate(a[::2])],y*y),y*at([(-1)**i*c for i,c in enumerate(a[1::2])],y*y)
def imag_defect(a):
    E=[(-1)**i*c for i,c in enumerate(a[::2])]
    O=[(-1)**i*c for i,c in enumerate(a[1::2])]
    return add(add(mul(E,E),mul([0,1],mul(O,O))),[-1])
def rn(x,q):
    if not x:return Q(0)
    if x<0:return -rn(-x,q)
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<Q(2)**e:e-=1
    assert Q(2)**e<=x<Q(2)**(e+1)
    d=Q(2)**(e+1-q);f=x/d;n,r=divmod(f.numerator,f.denominator)
    return d*(n+int(2*r>f.denominator or(2*r==f.denominator and n%2)))
def odd(n):
    while n%2==0:n//=2
    return n
def pair_table(P):
    # Fixed shared chain layout; duplicate the lower height if it already
    # bears an output coefficient, so opposite weights are independent slots.
    assert P[:3]==[Q(1),Q(1),Q(1,2)]
    A=[[],[Q(1,2)]];b=[Q(0),Q(1)];rep={0:0}
    def stage(j,w):
        i=len(A);row=[Q(0)]*i;row[j]=Q(1);A.append(row);b.append(w);return i
    for k in range(3,len(P)):
        h=k-2
        lo=stage(rep[h-1],-P[k]);rep.setdefault(h,lo)
        hi=stage(rep[h],P[k]);rep[h+1]=hi
    return A,b
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def stab(A,b):
    x=[Q(1)]*len(b);v=[Q(1)]
    for _ in b:
        v.append(dot(b,x));x=[dot(row,x)for row in A]
    return trim(v)
def order2(A,b):
    return sum(b)==1 and dot(b,list(map(sum,A)))==Q(1,2)
def rec_table(P,period,formats):
    A,b=pair_table(P);assert stab(A,b)==P and order2(A,b)
    # Every rational stage coefficient is dyadic. Storage preserves all
    # ordinary paid order conditions even at the smallest tested precision.
    for q in range(2,251):
        AQ=[[rn(a,q)for a in r]for r in A];bq=[rn(a,q)for a in b]
        assert AQ==A and order2(AQ,bq) and stab(AQ,bq)==trim([rn(a,q)for a in P])
    d=math.lcm(*(odd(a.denominator)for a in P));assert pow(2,period,d)==1
    for q in formats:
        assert all((rn(a,q+period)-a)*2**period==rn(a,q)-a for a in P)
    return dict(stages=len(b),oddDenominator=d,period=period,roundedTableChecks=249,
                A=[[str(a)for a in row]for row in A],b=list(map(str,b)))
def negative_example():
    P=list(map(Q,[1,1,Q(1,2),-80,Q(-7808,27)]))
    f=add([1],mul([0,1],mul(power([1,Q(16,3)],2),[1,Q(-61,6)])))
    assert P==f
    r=Q(3,16);assert at(P,-r)==1 and at(P,-2*r)==1-Q(231,128)
    assert Q(231,128)<2 and at(P,-Q(2,5))<-1
    t=rec_table(P,18,(11,24))
    e={q:(rn(P[4],q)-P[4])*2**q for q in (11,24)}
    assert e=={11:Q(-3584,27),24:Q(2048,27)}
    return dict(polynomial=list(map(str,P)),firstContact=str(r),nominalReachBracket=['3/8','2/5'],
                normalizedRNECoefficientChanges={str(k):str(v)for k,v in e.items()},**t)
def imaginary_example():
    P=list(map(Q,[1,1,Q(1,2),Q(-121088,14911),Q(-3968,481),Q(-524288,14911)]))
    r=Q(1,16);scaled=[a*r**i for i,a in enumerate(P)]
    assert scaled==list(map(Q,[1,Q(1,16),Q(1,512),Q(-473,238576),Q(-31,246272),Q(-1,29822)]))
    E,O=imagpair(P,r);assert (E,O)==(Q(480,481),Q(31,481))and E*E+O*O==1
    v1=Q(6695039,65536)
    assert imag_defect(scaled)==scale(mul(mul([0,0,1],power([-1,1],2)),[-v1,1]),Q(1,29822**2))
    assert v1>4
    M0=sum(abs(a)*2**i for i,a in enumerate(scaled)if i)
    M1=sum(i*abs(a)*2**(i-1)for i,a in enumerate(scaled)if i>=2)
    margin=r-M1-M0*(r+M1)
    assert margin==Q(32370056723,3642784497664)>0
    t=rec_table(P,180,(24,113))
    proj={}
    for q in (11,24,53,113):
        d=[rn(a,q)-a for a in P];R,I=imagpair(d,r);v=2**q*(E*R+O*I)
        proj[str(q)]=str(v)
    assert proj['24']=='-157/3940352'and proj['113']=='869/7880704'
    return dict(polynomial=list(map(str,P)),scaledCoefficients=list(map(str,scaled)),
                contact=[str(E),str(O)],firstContact=str(r),imagReachSquared=str(v1*r*r),
                halfDiskLower=str(2*r),horizontalDerivativeMargin=str(margin),
                normalizedContactRadialProjection=proj,**t)
def gamma(P,p):
    v=2*((p//2)+1)
    a=pad(P,v+1)
    d=lambda i:a[i]-Q(1,math.factorial(i))
    g=2*(-1)**(v//2)*(d(p+1)if p%2 else d(p+2)-d(p+1))
    F=pad(imag_defect(P),v//2+1)
    assert all(a==0 for a in F[:v//2])and F[v//2]==g
    return g
def negative_all(p):
    M=sum((k+1)*2**k for k in range(p));r=Q(1,4*M)
    coeff=[sum(Q(k-j+1,math.factorial(j+1))*(-r)**j for j in range(k+1))for k in range(p+1)]
    assert all(Q(k+1)-Q(k,2)*r<=v<=k+1 and v>0 for k,v in enumerate(coeff))
    B=[v/(-r)**k for k,v in enumerate(coeff[:-1])]
    P=add([1],mul(mul([0,1],power([1,1/r],2)),B))
    assert len(P)==p+3
    assert P[:p+1]==[Q(1,math.factorial(k))for k in range(p+1)]
    assert P[p+1]!=Q(1,math.factorial(p+1))
    assert at(P,-r)==1 and at(P,-2*r)>-1 and 2*r*M==Q(1,2)
    return dict(order=p,degree=len(P)-1,contact=str(r),halfStableRealExtent=str(2*r),polynomial=list(map(str,P)),
                maxSubtractionBound=str(2*r*M))
def tanh(p):
    c=[Q(0)]
    for n in range(p+1):c.append((Q(int(n==0))-sum(c[j]*c[n-j]for j in range(n+1)))/(2*(n+1)))
    assert c[1]==Q(1,2) and all(not c[k]for k in range(0,len(c),2))
    if p%2:return c[:p+1]
    c[p+1]+=1
    return c[:p+2]
def abs_poly(a,M):return sum(abs(v)*M**i for i,v in enumerate(a))
def derivative(a):return [i*a[i]for i in range(1,len(a))]
def divide_1_minus_w(a):
    assert at(a,1)==0
    z=[];s=Q(0)
    for x in a[:-1]:s+=x;z.append(s)
    assert mul([1,-1],z)==trim(a)
    return trim(z)
def compose_trunc(a,w,cap):
    z=[Q(0)];v=[Q(1)]
    for x in a:
        z=add(z,scale(v,x));v=mul(v,w,cap)
        if all(t==0 for t in v):break
    return z
def imaginary_all(p):
    W=tanh(p);v=2*(p//2+1);r=Q(1,16)
    # A rational, sufficient derivative certificate, with no optimization.
    while True:
        M=abs_poly(W,2*r)
        J=abs_poly(derivative(W[0:1]+[Q(0)]+W[2:]),2*r)
        if not (M<Q(1,4) and J<Q(1,4)):r/=2;continue
        R,I=imagpair(W,r);omega=I;assert not R and omega>0
        L=[1]if v%4==0 else[1,0,-2]
        V=scale(mul(mul([Q(0)]*v+[1],power([omega*omega,0,1],2)),L),Q((-1)**(v//2))/(1+omega*omega)**2)
        assert at(V,1)==1
        D=abs_poly(V,M);D1=abs_poly(derivative(V),M)
        U=(1+M)/(1-M);G=Q(1,2)+J
        M0=2*M/(1-M)+U*D
        M1=2*(2*M+M*M)*G/(1-M)**2+2*J+2*G*D/(1-M)**2+U*G*D1
        margin=1-M1-M0*(1+M1)
        if D<1 and margin>0:break
        r/=2
    K=mul([1,1],divide_1_minus_w(add([1],scale(V,-1))))
    P=pad(compose_trunc(K,W,v),v+1)
    assert P[:p+1]==[Q(1,math.factorial(k))for k in range(p+1)]
    assert P[p+1]!=Q(1,math.factorial(p+1))
    g=gamma(P,p)
    assert g==-2*Q(1,2)**v*omega**4/(1+omega**2)**2<0
    assert imagpair(W,0)==(0,0) and at(V,0)==0
    # Exact pair at the contact: V(i omega)=0, U(i omega) unit.
    Vr,Vi=imagpair(V,omega);assert not Vr and not Vi
    return dict(order=p,degree=(len(W)-1)*(len(K)-1),contact=str(r),leftHalfDiskLower=str(2*r),
                W=list(map(str,W)),V=list(map(str,V)),gamma=str(g),omega=str(omega),
                WBound=str(M),WDerivativeDeviation=str(J),VBound=str(D),horizontalDerivativeMargin=str(margin),
                paidAndLeadingCoefficients=list(map(str,P)),quotientPolynomial=list(map(str,K)))
def gamma_regressions():
    # Cover missing p+2 coefficient and both parity formulas exactly.
    n=0
    for p in range(1,21):
        for s in (p+1,p+2,p+3):
            for d in (-1,0,1):
                P=[Q(1,math.factorial(k))for k in range(p+1)]+[Q((-1)**k*(k+1)+d,k+2)for k in range(p+1,s+1)]
                gamma(P,p);n+=1
    return n
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--expected',type=Path);ap.add_argument('--out',type=Path);a=ap.parse_args()
    result=dict(scope='Exact rational nonzero-tangency examples and ordinary-order-preserving binary conversion; no ODE solves.',
      negativeRNE=negative_example(),imaginaryRNE=imaginary_example(),
      negativeAllOrders=[negative_all(p)for p in range(1,21)],
      imaginaryAllOrders=[imaginary_all(p)for p in range(1,21)],gammaRegressionChecks=gamma_regressions())
    raw=(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n').encode()
    rec=dict(rawSHA256=hashlib.sha256(raw).hexdigest(),rawBytes=len(raw))
    if a.expected:assert rec==json.loads(a.expected.read_bytes());print('EXPECTED PASS')
    if a.out:a.out.write_bytes(raw)
    print('RECEIPT '+json.dumps(rec,sort_keys=True,separators=(',',':')))
    print('SUMMARY '+json.dumps(dict(negative=result['negativeRNE'],imaginary=result['imaginaryRNE'],
      allOrders=[dict(p=z['order'],degree=z['degree'],contact=z['contact'],margin=z['horizontalDerivativeMargin'][:70])for z in result['imaginaryAllOrders']],
      gammaRegressionChecks=result['gammaRegressionChecks']),sort_keys=True,separators=(',',':')))
    return result
if __name__=='__main__':main()
