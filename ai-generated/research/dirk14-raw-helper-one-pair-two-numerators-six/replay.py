#!/usr/bin/env python3
"""Literal one-pair raw helper with two independent actual W10 numerators."""
from sympy import Matrix, Poly, Rational as Q, S, cancel, expand, interpolate, symbols
Y,t=symbols("Y t")
r,u,w=Q(1,2),Q(1,6),Q(3,4)
eta=Q(1,4); xi=S.One
Hn=1+Y
J=lambda f,y:Poly(f,Y).integrate().eval(y)
E=lambda f:6*((f.subs(Y,0)+f.subs(Y,1))/2-J(f,1))
fit=lambda xs,ys:expand(interpolate(list(zip(xs,ys)),Y))
ev=lambda f,y:S(f).subs(Y,y)
O,I=S.Zero,S.One
def sol(A,v):
    M=Matrix(A); assert M.det()!=0
    return list(M.inv()*Matrix(v))
def dot(x,y): return expand(sum(a*b for a,b in zip(x,y)))
nodes=[O,I,r,u]
g=[O,Q(1,6),O,O]
def pows(xs,n): return [[x**j for x in xs]for j in range(n+1)]
rows=[[O],[Q(1,2),Q(1,2)],sol(pows(nodes[:3],2),[J(Y**j,r)for j in range(3)])]
hr=dot(rows[2],g[:3])
assert hr!=0
d=sol(pows(nodes,2)+[g],[O,O,O,I])
lr=(dot(rows[2],[y**3 for y in nodes[:3]])-J(Y**3,r))/hr
lw=dot(d,[y**3 for y in nodes])
Ln=fit([r,w],[lr*ev(Hn,r),lw*ev(Hn,w)])
assert lr!=lw
ell=lambda y:ev(Ln,y)/ev(Hn,y)
A0=sol(pows(nodes,2)+[g],[*[J(Y**j,u)for j in range(3)],O])
A1=sol(pows(nodes,2)+[g],[O,O,O,I])
E0=dot(A0,[y**3 for y in nodes])-J(Y**3,u)
E1=dot(A1,[y**3 for y in nodes])
hu=E0/(ell(u)-E1)
assert hu!=0 and ell(u)!=E1
rows.append([a+hu*b for a,b in zip(A0,A1)])
P4=fit([r,u,w],[((dot(A,[x**4 for x in xs])-J(Y**4,y))/h)*ev(Hn,y)
          for y,h,A,xs in [(r,hr,rows[2],nodes[:3]),(u,hu,rows[3],nodes)]]+
          [dot(d,[x**4 for x in nodes])*ev(Hn,w)])
P=lambda y:ev(P4,y)/ev(Hn,y)
m=Y*(Y-r)*(Y-u)*(Y-1)
K=P(1)-(1+r+u)*ell(1)
assert K!=0
ht=-2*J(m,1)/K
assert ht!=0
xt=[*nodes,I];gt=[*g,-Q(1,6)]
at=sol(pows(xt,3)+[gt],
       [J(Y**j,1)-E(Y**j)/6+(ht*ell(1) if j==3 else O)for j in range(4)]+[ht-Q(1,12)])
C5=fit([r,u,w,I],[
 ((dot(A,[x**5 for x in xs])-J(Y**5,y)-gg*E(Y**5))/h)*ev(Hn,y)
 for y,h,A,xs,gg in [(r,hr,rows[2],nodes[:3],O),(u,hu,rows[3],nodes,O),
                    (I,ht,at,xt,-Q(1,6))]][:2]+
 [dot(d,[x**5 for x in nodes])*ev(Hn,w),
  ((dot(at,[x**5 for x in xt])-J(Y**5,I)+E(Y**5)/6)/ht)*ev(Hn,I)])
hp=[O,O,hr,hu]; js=[O,O,hr*ell(r),hu*ell(u)]
qval=[dot(rows[2],hp[:3])/hr,dot(rows[3],hp)/hu,(dot(at,[*hp,ht])+t)/ht]
QH=fit([r,u,I],[ev(Hn,y)*v for y,v in zip([r,u,I],qval)])
selfw=ev(QH,w)/ev(Hn,w)-dot(d,hp)
qj=[dot(rows[2],js[:3])/hr,dot(rows[3],js)/hu,
    dot(d,js)+selfw*ell(w),(dot(at,[*js,ht*ell(1)])+t*ell(w))/ht]
QJ=fit([r,u,w,I],[ev(Hn,y)*v for y,v in zip([r,u,w,I],qj)])
leading=Poly(QJ,Y).nth(3)
piv=expand(leading).coeff(t)
assert piv==0 and leading==0
tap=Q(1,3)
QH,QJ,sw=[expand(f.subs(t,tap))for f in [QH,QJ,selfw]]
assert Poly(QJ,Y).degree()<=2 and tap!=0
W=[O,I,r,u,w,I]
b=[I,-2,3,-4,O,-2]
H=[O,O,3*hr,-4*hu,xi,-2*ht]
G=[O,-Q(1,3),O,O,O,Q(1,3)]
D3=[v*ell(y)for v,y in zip(H,W)]
M=[[O]*6 for _ in range(6)]
for i,A in enumerate(rows):
    for j,a in enumerate(A): M[i][j]=eta*b[i]*a/b[j]
for j,a in enumerate(d): M[4][j]=eta*xi*a/b[j]
M[4][4]=eta*sw
for j,a in zip([0,1,2,3,5],at):M[5][j]=eta*b[5]*a/b[j]
M[5][4]=eta*b[5]*tap/xi
act=lambda f:[dot(A,f)/eta for A in M]
assert all(M[i][j]==0 for i in range(6)for j in range(i+1,6))
assert sum(G)==0 and b[1]==b[5]!=0 and H[1]==0 and H[5]!=0
assert len(set(W))==5 and all(ev(Hn,y)!=0 for y in W)
assert all(a==h+g0/2 for a,h,g0 in zip(act(G),H,G))
laws=[lambda y:O]*3+[ell,P,lambda y:ev(C5,y)/ev(Hn,y)]
for j,F in enumerate(laws):
    src=[p*y**j for p,y in zip(b,W)]
    tar=[p*J(Y**j,y)+g0*E(Y**j)+h*F(y)for p,y,g0,h in zip(b,W,G,H)]
    assert act(src)==tar,(j,act(src),tar)
for JX,QX in [(H,QH),(D3,QJ)]:
    v=act(JX)
    assert v==[h*ev(QX,y)/ev(Hn,y)for h,y in zip(H,W)]
    WJ=act([(y-w)*xx for y,xx in zip(W,JX)])
    U=fit([r,u,w,I],[WJ[i]*ev(Hn,W[i])/H[i]for i in [2,3,4,5]])
    assert Poly(U,Y).degree()<=3
    assert WJ==[h*ev(U,y)/ev(Hn,y)for h,y in zip(H,W)]

assert E(Y**3)==Q(3,2)
assert [act([p*y**3 for p,y in zip(b,W)])[i]-b[i]*W[i]**4/4-Q(3,2)*G[i]
        for i in range(6)]==D3
assert ht/2!=0 and M[5][4]==-Q(1,6) and M[4][4]==-Q(47,1600)
assert ell(r)==Q(9,4) and ell(u)==Q(7,4) and ell(w)==Q(5,2)
p=Y*(28*Y**2-21*Y+3)/36
sg=Q(7,20)-Y/5
assert expand(Poly(p,Y).integrate().as_expr()-sg*p-Q(7,20)*m)==0
assert all((y-w)*h/ev(Hn,y)==-ev(p,y)/6 for y,h in [(r,hr),(u,hu),(I,ht/2)])
print("Literal reverse rows 0,1,1/2,1/6,3/4,1 with raw helper self -47/1600 and outgoing tap -1/6.")
print("Independent true H and adjusted third-defect numerators 1+Y and 11/8+4Y.")
print("All 36 scalar and 24 direct/shifted original marked outputs passed; no further row or quadrature claimed.")
