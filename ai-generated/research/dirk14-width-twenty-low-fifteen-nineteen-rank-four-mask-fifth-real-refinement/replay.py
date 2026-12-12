#!/usr/bin/env python3
"""Exact real interval witness that the rank-four fifth probe adds a restriction."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, prod
import sys


S=10**74
LEFT=Q("-4.119277070073871906343373318799")
RIGHT=Q("-4.119277070073871906343373318798")
CENTERS=(-160,39,181,387,613,819,961,1160)
SPECIAL=frozenset((0,5,6,7))
CROSS=(0,5,6,7)


class I:
    """Interval endpoints in units of 1/S, always rounded outward."""
    __slots__=("lo","hi")

    def __init__(self,lo,hi=None):
        if hi is None:
            if isinstance(lo,I):
                self.lo,self.hi=lo.lo,lo.hi
                return
            hi=lo
        low=Q(lo)*S
        high=Q(hi)*S
        self.lo=low.numerator//low.denominator
        self.hi=-(-high.numerator//high.denominator)

    @staticmethod
    def raw(lo,hi):
        obj=object.__new__(I)
        obj.lo,obj.hi=lo,hi
        return obj

    def __add__(self,r):
        r=asI(r)
        return I.raw(self.lo+r.lo,self.hi+r.hi)
    __radd__=__add__

    def __neg__(self):
        return I.raw(-self.hi,-self.lo)

    def __sub__(self,r):
        return self+-asI(r)

    def __rsub__(self,r):
        return asI(r)+-self

    def __mul__(self,r):
        r=asI(r)
        corners=(self.lo*r.lo,self.lo*r.hi,self.hi*r.lo,self.hi*r.hi)
        return I.raw(min(corners)//S,-(-max(corners)//S))
    __rmul__=__mul__

    def recip(self):
        assert self.sign()
        return I.raw((S*S)//self.hi,-(-(S*S)//self.lo))

    def __truediv__(self,r):
        return self*asI(r).recip()

    def __rtruediv__(self,r):
        return asI(r)*self.recip()

    def sign(self):
        return 1 if self.lo>0 else -1 if self.hi<0 else 0


def asI(x):
    return x if isinstance(x,I) else I(x)


def val(poly,x):
    a=0
    for c in reversed(poly):
        a=a*x+c
    return a


def leg(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def hull(t):
    return [a+t*b for a,b in zip(leg(8),leg(6)+[0,0])]


def root_boxes(t):
    f=hull(t)
    boxes=[]
    for r in CENTERS:
        a,b=Q(r-2,1000),Q(r+2,1000)
        sa=val(f,a)
        assert sa*val(f,b)<0
        while b-a>Q(1,10**63):
            c=(a+b)/2
            sc=val(f,c)
            if not sc:
                a,b=c,c
                break
            if sc*sa>0:
                a,sa=c,sc
            else:
                b=c
        assert a<b
        boxes.append((a,b))
    return boxes


def mul(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h


def delta3(h,clocks,vs):
    r,s,t=clocks
    x,y,z=h
    a,b,c=vs
    return a*y*z*(t-s)-b*x*z*(t-r)+c*x*y*(s-r)


def tests(boxes,direct,check_fifth):
    R=tuple(I(a,b) for a,b in boxes)
    assert all(r.sign() for r in R)
    v=[]
    for i in range(8):
        f=[I(1)]
        for j,r in enumerate(R):
            if j!=i:
                f=mul(f,[-r,I(1)])
        moment=sum(c/(k+1) for k,c in enumerate(f))
        assert moment.sign(), (i, 'ordinary weight numerator')
        v.append(1/moment)

    def pref(nodes,x):
        ans=[]
        for k in nodes:
            other=(I(0),)+tuple(R[j] for j in nodes if j!=k)
            r=R[k]
            if direct:
                c=[I(1)]
                for y in other:
                    den=(r-y).recip()
                    c=mul(c,[-y*den,den])
                der=lambda a:[j*a[j] for j in range(1,len(a))]
                ds=val(der(c),r)
                cc=mul(c,c)
                fj=mul(cc,[1+2*r*ds,-2*ds])
                mj=mul(cc,[r,I(-1)])
                ans.append((val(der(fj),x),val(fj,x),val(der(mj),x),val(mj,x)))
            else:
                c=prod((x-y)/(r-y) for y in other)
                A=sum(1/(r-y) for y in other)
                B=sum(1/(x-y) for y in other)
                q=1-2*(x-r)*A
                ans.append((2*c*c*(B*q-A),c*c*q,-c*c*(1+2*(x-r)*B),-c*c*(x-r)))
        return tuple(zip(*ans))

    @lru_cache(None)
    def hermite(nodes,i):
        return pref(nodes,R[i])

    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    roles=(CROSS,) if not check_fifth else (
        (a,t,d,e) for a,t in combinations(range(8),2)
        for d,e in permutations([i for i in range(8) if i not in (a,t)],2))
    outside=internal=fifth=0
    for a,t,d,e in roles:
        rr,tt,dd,ee=[R[i] for i in (a,t,d,e)]
        ss=(rr,tt,dd)
        vs=[v[i] for i in (a,t,d)]
        p=dd*(dd-rr)*(dd-tt)
        P=p*p
        B=2*P*(1/dd+1/(dd-rr)+1/(dd-tt))
        f2,Jf2,_,_=hermite((a,t),d)
        f,Jf,m,Jm=hermite((a,t,d),e)
        W,N=dot(vs,f),dot(vs,Jf)-v[e]
        hh=[B*j-P*g for g,j in zip(f2,Jf2)]
        forms=[]
        for h in ((B,I(0),hh[0]),(I(0),B,hh[1])):
            c=[(r-ee)*z for r,z in zip(ss,h)]
            u=N*dot(c,f)-W*dot(c,Jf)
            p_e=dot(h,m)
            v_e=N*(W*(p_e+dot(h,Jf))-N*dot(h,f))-W*W*dot(h,Jm)
            forms.append((u,v_e))
        D=forms[0][0]*forms[1][1]-forms[1][0]*forms[0][1]
        if not check_fifth:
            return D.sign()
        if frozenset((a,t,d,e))!=SPECIAL:
            assert D.sign(),(a,t,d,e,"fourth")
            outside+=1
            continue
        assert B.sign() and W.sign(),(a,t,d,e,"guards")
        X,Y=forms[1][0],-forms[0][0]
        assert X.sign() or Y.sign(),(a,t,d,e,"kernel row")
        h=(B*X,B*Y,hh[0]*X+hh[1]*Y)
        assert delta3(h,ss,vs).sign(),(a,t,d,e,"trace")
        ch=[r*z for r,z in zip(ss,h)]
        phie,psie=dot(h,f),dot(ch,f)
        M=W*(dot(h,m)+dot(h,Jf))-N*phie
        for g,z in enumerate(R):
            if g in (a,t,d,e):
                continue
            ff,jj,mm,jmm=hermite((a,t,d),g)
            o,jo=dot(vs,ff),dot(vs,jj)
            xi=W*dot(h,ff)-phie*o
            jxi=W*dot(h,jj)-phie*jo
            xj=W*dot(ch,ff)-psie*o
            jxj=W*dot(ch,jj)-psie*jo
            u=xj-z*xi
            w=jxj-z*jxi+(psie-z*phie)*v[g]
            pp=W*W*dot(h,mm)-M*o
            jp=W*W*dot(h,jmm)-M*jo
            test=-W*xi*w*w+(pp+W*(jxi+phie*v[g]))*w*u-(jp+M*v[g])*u*u
            assert test.sign(),(a,t,d,e,g,"fifth")
            fifth+=1
        internal+=1
    assert (outside,internal,fifth)==(828,12,48)
    print("Uniform bracket: 8 distinct nonzero clocks and 8 nonzero ordinary weights.")
    print(f"Uniform bracket: {outside} nonzero fourth determinants; "
          f"{internal} guarded fourth roles and {fifth} nonzero fifth tests.")


def main(direct):
    left,right=root_boxes(LEFT),root_boxes(RIGHT)
    sl,sr=tests(left,direct,False),tests(right,direct,False)
    assert sl*sr==-1
    print(f"Fixed symmetric slice: endpoint fourth signs {sl:+d}, {sr:+d} on role 1,6,7,8.")
    full=[(min(a,c),max(b,d)) for (a,b),(c,d) in zip(left,right)]
    assert all(full[i][1]<full[i+1][0] for i in range(7))
    assert full[0][1]<0<full[1][0] and full[-1][0]>1
    for a,b in full:
        la,ra=val(hull(LEFT),a),val(hull(RIGHT),a)
        lb,rb=val(hull(LEFT),b),val(hull(RIGHT),b)
        assert la*ra>0 and lb*rb>0 and la*lb<0
    tests(full,direct,True)


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    main(bool(sys.argv[1:]))
