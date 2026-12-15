#!/usr/bin/env python3
"""Proportional third-old chart, with the terminal at the other old site or 1."""
from math import factorial, isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError('Run the exact replay with assertions enabled.')
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball,hull,integ,peval,replay_root

_,v,w,p3,gamma,_,_=replay_root(head["packet"]/"root.json")
hull_head=hull([1-gamma*x for x in (v,w,p3)])
moments=[integ(hull_head,j)/gamma**j for j in range(7)]
zero,one=Ball.fromval(0),Ball.fromval(1)
det=head["det"]

def sep(v):
    assert not v.contains0()
    return v

rows=[[moments[i+j] for j in range(5)] for i in range(3)]+[
    [moments[i+j+1]/(j+1) for j in range(5)] for i in range(2)]
den=sep(det(rows))
def solve(b):
    return [det([[b[i] if j==k else rows[i][j] for j in range(5)]
                  for i in range(5)])/den for k in range(5)]
R0,R1,R2,V0,V1=map(solve,([one,zero,zero,one,zero],[zero,one,zero,zero,one],
                        [zero,zero,one,zero,zero],[zero,zero,zero,one,zero],
                        [zero,zero,zero,zero,one]))
def RT(t):
    return [a+t*b+t*t*c for a,b,c in zip(R0,R1,R2)]
def VT(t):
    return [a+t*b for a,b in zip(V0,V1)]

def M(f):
    assert len(f)<=len(moments)
    return sum(a*b for a,b in zip(moments,f))
def JN(f):
    return [zero]+[a/(j+1) for j,a in enumerate(f)]
def cover(co, depth=73):
    sep(co[-1])
    n=len(co)-1
    out=[]
    for sign in (-1,1):
        bs=[a*factorial(i)*factorial(n-i)*sign**i for i,a in enumerate(co)]
        stack=[(bs,0,0)]
        while stack:
            row,k,h=stack.pop()
            if all(v.lo>0 for v in row) or all(v.hi<0 for v in row):continue
            if h==depth or all(v.contains0() for v in row):
                assert k+1<1<<h
                st=Ball.unit>>h
                t=Ball(k*st,(k+1)*st)
                out.append(sign*t/(one-t))
                continue
            left,right=[row[0]],[row[-1]]
            while len(row)>1:
                row=[Ball((u.lo+v.lo)//2,(u.hi+v.hi+1)//2)
                     for u,v in zip(row,row[1:])]
                left.append(row[0]);right.append(row[-1])
            stack.extend(((left,2*k,h+1),(right[::-1],2*k+1,h+1)))
    merged=[]
    for t in sorted(out,key=lambda v:v.lo):
        if merged and merged[-1].hi>=t.lo:
            merged[-1]=Ball(merged[-1].lo,max(merged[-1].hi,t.hi))
        else:merged.append(t)
    return merged

# Monic quotient in X; divisibility follows from the prescribed two old values.
def scale(A,v):
    return [v*a for a in A]
def add(*rows):
    return [sum(row[i] for row in rows if i<len(row))
            for i in range(max(map(len,rows)))]
def mul(p,q):
    out=[zero]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return out
def transformed(K0,c0,d0,pc,pd,Q0,JQ):
    ac,ad=peval(K0,c0)/pc,peval(K0,d0)/pd
    L=[(c0*ad-d0*ac)/(c0-d0),(ac-ad)/(c0-d0)]
    rem=add(K0,mul(add(Q0,scale(JQ,-1)),L))
    ans=[zero]*3
    for j in (2,1,0):
        ans[j]=rem[j+2]
        for k,v in enumerate(Q0):
            rem[j+k]-=v*ans[j]
    assert all(v.contains0() for v in rem)
    return ans,L
def res(a,b):
    n,m=len(a)-1,len(b)-1
    return det([[zero]*i+a+[zero]*(m-i-1) for i in range(m)]+[
                      [zero]*i+b+[zero]*(n-i-1) for i in range(n)])
def eno(v):
    return head["enclose"](v,9)

def derivative(p):
    return [i*p[i] for i in range(1,len(p))]

def padded(q,n):
    assert len(q)<=n
    return q+[zero]*(n-len(q))

k=isqrt(2*Ball.unit**2)
assert k*k<2*Ball.unit**2<(k+1)*(k+1)
root2=Ball(k,k+1)
pairs=((2-root2,2+root2),(2-root2,3-2*root2),(2+root2,3+2*root2))
counts=[]
floor=Ball.unit<<300
for pair in pairs:
    for c0,d0 in (pair,pair[::-1]):
        q0=hull([c0,d0])
        jq0=JN(q0)
        pc,pd=map(sep,(peval(jq0,c0),peval(jq0,d0)))
        JXQ=JN([zero]+q0)
        g,beta=transformed(JXQ,c0,d0,pc,pd,q0,jq0)
        f=add(g,[zero,-one])
        bc=peval(beta,c0)
        for is_old,T in ((True,d0),(False,one)):
            model_R=RT(T)
            rr,ll=transformed(model_R,c0,d0,pc,pd,q0,jq0)
            rc=sep(peval(model_R,c0))
            r_c=rc/pc
            a0=padded(add(scale(add([one],f),r_c),scale(rr,c0-2-bc)),3)
            a1=padded(add(scale(f,r_c),mul(rr,[-bc,one])),4)
            sep(res(a0,a1))
            A=add(scale(mul(a0,add([beta[1]],f)),-1),scale(a1,f[2]))
            B=add(scale(mul(a0,add([zero,one],scale(beta,-1),scale(f,2))),-1),
                  scale(mul(a1,derivative(f)),-1))
            C=add(scale(a1,rr[2]),scale(mul(a0,add([ll[1]],rr)),-1))
            D1=add(scale(mul(a1,derivative(rr)),-1),
                   mul(a0,add(ll,scale(rr,-2))))
            pg=padded(add(mul(A,D1),scale(mul(B,C),-1)),9)
            assert pg[8].contains0()  # exact degree-eight cancellation in the proof
            Ys=cover(pg[:8],73)
            solved=checked=0
            for y in Ys:
                t0,t1=peval(a0,y),peval(a1,y)
                if t1.contains0():
                    # The separated resultant rules out an actual root of both.
                    # A nonzero numerator and the other gates still must rule out
                    # this interval before treating it as empty.
                    raise AssertionError("unexpected third-row pivot loss")
                eta=-t0/t1
                qa,qb,qc,qd=[peval(k,y) for k in (A,B,C,D1)]
                s0=qb/qa if not qa.contains0() else qd/sep(qc)
                z=y+s0
                if not (qa*s0-qb).contains0() or not (qc*s0-qd).contains0():continue
                solved+=1
                fixed=[y,z,c0,d0,one]
                for i,t in enumerate(fixed):
                    for u in fixed[:i]:
                        sep(t-u)
                b5=hull(fixed)
                extra=M([zero]+b5)/sep(M(b5))
                for t in fixed:
                    sep(extra-t)
                ry=peval(rr,y)
                def vals(K0):
                    rk,lk=transformed(K0,c0,d0,pc,pd,q0,jq0)
                    c_read=peval(rk,y)-ry*peval(K0,c0)/rc
                    z_read=rk[2]*(z+y)+rk[1]+eta*(peval(lk,z)+(z-y-2)*peval(rk,y))
                    return c_read,z_read
                ev,fv=vals(VT(T))
                for tau in ((one,extra) if is_old else (d0,extra)):
                    et,ft=vals(RT(tau))
                    gate=sep(et*fv-ev*ft)
                    floor=min(floor,min(abs(gate.lo),abs(gate.hi)))
                    checked+=1
            counts.append((len(Ys),solved,checked))
            print("third-old, old-terminal branch",head["enclose"](c0,7),
                  head["enclose"](d0,7),head["enclose"](T,7),counts[-1],flush=True)
assert counts==[(k,k,2*k) for k in (3,3,5,5,5,5,3,3,5,5,3,5)]
assert floor>=Ball.unit
print("Third-old fixed-terminal: 50 early pairs and 100 strict penultimate gates.")
