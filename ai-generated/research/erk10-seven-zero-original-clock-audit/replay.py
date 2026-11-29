"""Independent original-physical-clock elimination in the regular z=7 chart."""
import itertools
import sympy as S

X,p,w,q=S.symbols("X p w q")
def mass(f):
    return sum(c/(k[0]+1) for k,c in S.Poly(f,X).terms())
def J(f):
    return sum(c*X**(k[0]+1)/(k[0]+1) for k,c in S.Poly(f,X).terms())
L4=lambda x:42*x**4-84*x**3+56*x**2-14*x+1
H=lambda x:x*L4(x)
U=X**2*(X-p)**2
Uq=(1-X)**2*(X-q)**2
M=S.expand(mass((w*U-X*U+J(U))*Uq))
F=S.cancel((p**5*H(w)-w**3*(10*p**2-15*p*w+6*w**2)*H(p))/(p*w*(w-p)))
T=X*(1-X)*(X-p)*(X-w)*(X-q)
mom=[mass(X**j*T) for j in range(5)]
K=S.expand(S.det(S.Matrix(3,3,lambda i,j:mom[i+j])))
L=S.factor(S.resultant(M,K,q))
assert (S.degree(L,p),S.degree(L,w)) == (12,9)
full=S.Poly(S.resultant(F,L,w),p)
factors=S.factor_list(full)[1]
assert sorted((g.degree(),m) for g,m in factors)==[(4,6),(57,1)]
for g,m in factors:
    if g.degree()==4: assert g.monic()==S.Poly(L4(p),p).monic()
    else: f57=g
assert f57.is_irreducible

P=53
def mod(a):
    a=S.Rational(a); return int(a.p)*pow(int(a.q),-1,P)%P

def red(f,x):
    f=S.Poly(f,x)
    d={(k[0],):mod(c) for k,c in f.terms()}
    return S.Poly.from_dict(d,(x,),modulus=P)

def one_fibre(f,g,x,a):
    fr,gr=red(f,x),red(g,x)
    assert fr.degree()==S.degree(f,x) and gr.degree()==S.degree(g,x)
    assert S.gcd(fr,gr)==S.Poly(x-a,x,modulus=P)

pr,wr,qr=26,10,46
f0=red(f57.as_expr(),p)
assert f0.degree()==57 and mod(f0.eval(pr))==0 and mod(f0.diff().eval(pr))!=0
one_fibre(F.subs(p,pr),L.subs(p,pr),w,wr)
fibre={p:pr,w:wr,q:qr}
one_fibre(M.subs({p:pr,w:wr}),K.subs({p:pr,w:wr}),q,qr)
mm=[mod(u.subs(fibre)) for u in mom]
m0,m1,m2,m3,m4=mm
piv=(m0*m2-m1*m1)%P
assert piv
u=(m0*m3-m1*m2)*pow(piv,-1,P)%P
v=(m1*m3-m2*m2)*pow(piv,-1,P)%P
poly=lambda x:(x*x-u*x+v)%P
extra=[a for a in range(P) if not poly(a)]
assert extra==[9,19]
a,b=extra
tr=mod(S.Rational(pr,2)); assert tr==13
nodes=[0,pr,wr,qr,a,b,1]
def cardinal(x):
    num=S.prod(X-y for y in nodes if y!=x)
    return mod(mass(num)/num.subs(X,x))
mass_at={x:cardinal(x) for x in nodes}
assert list(mass_at.values())==[40,33,8,24,27,32,49]
for j in range(10):
    assert (j+1)*sum(mass_at[x]*pow(x,j,P) for x in nodes)%P==1
g2=poly(mod(S.Rational(1+qr,2)))
g3=(3*(1-qr)**2-4*(2-a-b)*(1-qr)+6*(1-a)*(1-b))%P
assert (g2,g3)==(52,33)
t=tr
w_div_t=mod(S.Rational(wr,t))
rclip=[1,-4,-w_div_t**2*(w_div_t-2)]
R0=lambda x:(42*x*x+25*x+51)%P
Rker=lambda x:(x-t)*(x-pr)*(x-wr)%P
assert [R0(t),R0(pr),R0(wr)]==[v%P for v in rclip]
def test_det(a,b):
    div=pow(1-qr,-1,P)
    x,y=((1-a)*div)%P,((1-b)*div)%P
    W=lambda R,z:(1-z)*mass_at[z]*S.prod(z-other for other in nodes[:-1] if other!=z)*R(z)%P
    def gates(R):
        return ((2*y-1)*W(R,b)-(2*x-1)*W(R,a),
            (2*y-1)*W(R,qr)-(6*x*y-4*(x+y)+3)*W(R,a))
    u,v=gates(R0)
    U,V=gates(Rker)
    return (u*V-v*U)%P
dets=[test_det(*ab) for ab in itertools.permutations(extra)]
assert dets in ([4,46],[49,7])
if dets==[49,7]: dets=[(-d)%P for d in dets]  # orientation of the determinant
assert dets==[4,46]
print("exact projection factors:",[(g.degree(),m) for g,m in factors])
print("prime 53:",pr,wr,qr,extra,"moment rank pivot",piv)
print("three physical alternatives:",g2,g3,dets)
