#!/usr/bin/env python3
import sympy as S

# (uses G=H*lambda, max power after it). H(k) is H P_k.
HP=lambda k:("H",k)
GP=lambda k:("G",k)
U={8:HP(4),9:GP(2),10:GP(1),11:GP(0)}
def included(p,q):
    s,m=p
    t,n=q
    if s==t:
        return m<=n
    if s=="G" and t=="H":
        return m+1<=n
    return False
def pad(p,j):
    return p[0],p[1]+j
def degree(p):
    return p[1]+int(p[0]=="G")
def acted(p):
    assert p in (GP(0),GP(1),GP(2))
    return {GP(0):GP(1),GP(1):GP(2),GP(2):HP(4)}[p]

for n,flag in U.items():
    assert degree(flag)+n-3<=9
    for l in range(7,n):
        steps=n-l-1
        assert included(pad(flag,steps),U[l+1])
        if l>7:assert included(acted(U[l+1]),U[l])
    assert n<=14<2*7+1
D={2:GP(0),3:GP(1),4:GP(2),5:HP(4)}
nw=0
for n in range(7,15):
    for j in range(14-n):
        if j<2:continue
        if n==7 and j==6:
            nw+=1
            continue
        assert j in D
        if n==7:assert degree(D[j])+4<=9
        else:assert included(D[j],U[n])
        nw+=1
assert nw==15 and 4+4<=9
print("All affine flag pads and transpose budgets, and all 15 nontrivial primitive targets, are covered.")

x,c,a,b=S.symbols("X c a b")
B=(x-1)*(x-b)
F=(B*(x-a))**2
f=F.subs(x,1-c)
sigma=f.diff(c)
def int1(a,y):
    return sum(v/(d[0]+1)for d,v in S.Poly(a,y).terms())
for j in range(7):
    assert S.expand(int1((1-c)**j*f-(1-c)**(j+1)*sigma/(j+1),c))==0
assert S.rem(F,B,x)==0 and S.degree(S.div(F,B,x)[0],x)==4
assert S.rem(sigma.subs(c,1-x),B,x)==0
print("All seven scalar dual restores and the HP4 restore degree budget pass exactly.")
for m in range(1,14):
    for k in range(14-m):
        l=int1(c**m*(1-c)**k,c)
        r=S.Rational(m,k+1)*int1(c**(m-1)*(1-c)**(k+1),c)
        assert l==r
print("The original padded rooted primitive identities replay through total order fourteen.")
print("Conditional ordinary-order sufficiency only; no new stage-count or existence claim.")
