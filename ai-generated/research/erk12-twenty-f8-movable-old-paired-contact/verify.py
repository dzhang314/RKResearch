"""Exact degree-nine forward dual and separated final-mixture norm equations."""
from math import prod
from flint import fmpz_mpoly_ctx
import sympy as S

def log(*a):print(*a)
T,x,c,p,s,X=S.symbols('T x c p s X')
Q=S.Rational
G=lambda x:x**5-Q(5,2)*x**4+Q(25,11)*x**3-Q(10,11)*x*x+Q(5,33)*x-Q(1,132)
H=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
g=G(1)
N=12*T*T-45*T+40;D=15*(T-2)**2
C=T*N-2*D
K=3*T*T*N*N-15*T*N*D+20*D*D
L=[]
for i in range(3):
    e=(16*T*T*N**(i+1)*(N-D)*(N-s*D)*D**(2-i)
        -2**(i+1)*T**(2-i)*N**3*K*(2-T)*(2-s*T))
    e=S.cancel(e/(N*(N-D)*C))
    assert e.is_polynomial(T,s)
    L.append(e)
assert [S.degree(e,T)for e in L]==[9,8,7]
assert S.discriminant(N-D,T)==-15
A=N/D; B=2/T; Wt=T**3*N**3*K/(16*D**5)
P=X*(X-1)*(X-s)
for i in range(3):
    E=P*X**i
    b=E.subs(X,A)-Wt*E.subs(X,B)
    assert S.cancel(L[i]*N*(N-D)*C-b*16*D**5*T*T)==0
log('literal forward dual degree bounds',[S.degree(e,T)for e in L])

def I(h):return S.Poly(h,X).integrate().as_expr()
U=[];W=[]
for i in range(3):
    h=I(P*X**i)
    U.append(S.cancel((s*G(s)*h.subs(X,p)-p*G(p)*h.subs(X,s))/(p*s*(p-s))))
    W.append(S.cancel((s*G(s)*h.subs(X,1)-g*h.subs(X,s))/(s*(1-s))))
assert all(e.is_polynomial(p,s)for e in U+W)
row=[u+c*w for u,w in zip(U,W)]
a,b,d=row
# Actual guarded real contact per source, in normalized penultimate row U+cW.
Cc=T*D*d-(T*N+2*D)*b+2*N*a
Rq=S.cancel((120*T*(T-2)*(b*D-a*N)*(N-D)*(N-s*D)
 +N*N*K*(b*T-2*a)*(2-s*T))/C)
Rq=S.cancel((Rq-48*(s-1)*Cc)/(T-2))
Rq=S.cancel((Rq-72*(s-1)*(T-3)*Cc)/(N-D))
assert Rq.is_polynomial(T,c,p,s) and S.degree(Rq,T)==6
# Direct span gate keeps L and early/late couplings visible.
span=S.expand(S.Matrix([U,W,L]).det())
assert S.degree(span,T)==9
U2=[U[i+1]-p*U[i]for i in range(2)]
W2=[W[i+1]-p*W[i]for i in range(2)]
L2=[L[i+1]-p*L[i]for i in range(2)]
h=S.Poly(span,T,p,s).clear_denoms()[1].primitive()[1]
log('contact span degree',h.degree_list(),len(h.terms()))

dd=S.cancel((H(p)*G(s)-H(s)*G(p))/(s-p))
Nn=S.expand(dd*(X-p)*G(X)+G(s)*(G(p)*H(X)-H(p)*G(X)))
M=S.cancel(Nn.subs(X,x)/((x-p)*(x-s)))
V3=I(P*(X-p));V4=I(X*P*(X-p))
C3=fmpz_mpoly_ctx.get(('z','c','p','s'))
C2=fmpz_mpoly_ctx.get(('c','p','s'))
def fm(f,z):
    h=S.Poly(f,z,c,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
    return C3.from_dict({j:int(v)for j,v in h.terms()})
def un_z(f):
    d=f.to_dict();assert all(i==0 for i,j,k,m in d)
    return C2.from_dict({(j,k,m):int(v)for (i,j,k,m),v in d.items()})
def keep(k,f,z,guard):
    log(k,'input',f.degrees(),z.degrees(),len(f.to_dict()),len(z.to_dict()))
    c=f.resultant(z,'z')
    log(k,'resultant',c.degrees(),len(c.to_dict()))
    scalar,fs=c.factor()
    assert c==scalar*prod(v**l for v,l in fs)
    log(k,'factor degrees',[(v.degrees(),l)for v,l in fs])
    js=[v for v,l in fs if all(g%v for g in guard)]
    log(k,'not original units',[(v.degrees(),len(v.to_dict()))for v in js])
    assert len(js)==1
    target=js[0]
    assert any(v==target and n==1 for v,n in fs)
    return un_z(target)
GU=[fm(v,x)for v in (p,s,p-1,s-1,p-s,G(p),G(s),dd,Nn.subs(X,0),Nn.subs(X,1),c,
    S.diff(Nn,X).subs(X,p),S.diff(Nn,X).subs(X,s))]
# Jacobian rank on actual W2 was already paid and these two coefficients are
# nonzero in both regular charts; no division by computed r/q value.
mp=fm(M,x)
contact=keep('head',fm(Cc,T),fm(Rq,T),GU)
assert contact.degrees()==(9,36,48)
for kind,rho in [('last',s),('penult',p)]:
    # At actual physical q, x is q here only for the eliminant variable.
    # q-primitive det is constrained by the actual third-last row:
    # r-last uses R_p-R_q, r-penult uses R_q-R_s. Signs are irrelevant.
    z=p if kind=='last'else s
    v=[S.cancel((z*G(z)*f.subs(X,x)-x*G(x)*f.subs(X,z))/
                (z*x*(x-z)))for f in (V3,V4)]
    z0,z1=[u+c*w for u,w in zip(U2,W2)]
    beta=fm(S.expand(z0*v[1]-z1*v[0]),x)
    out_late=keep(kind+'_late',mp,beta,GU)
    assert out_late.degrees()==((4,36,40) if kind=='last' else (4,40,36))

    # r=1-rho; x is now the first primal clock, independent from q.
    r=1-rho;l=1-x
    Z=l**3*(6*l*l-15*r*l+10*r*r)
    u=-G(rho)*Z+G(x)*r**5
    jt=g*r*S.diff(Nn,X).subs(X,rho)*Z
    jp=Nn.subs(X,1)*u
    up=g*(p-s)*c
    vp=(1-s)*G(p)
    alt=up*(jt+jp)+vp*jt if kind=='last'else up*jp-vp*jt
    out_old=keep(kind+'_old',mp,fm(S.expand(alt),x),GU)
    assert out_old.degrees()==((4,28,48) if kind=='last' else (4,48,28))

# Check the normalization and swap on arbitrary row coordinates.
a,b,c0,d,e,f,lm=S.symbols('a b c0 d e f lm')
u,v,w=(S.Matrix([a,b]),S.Matrix([c0,d]),S.Matrix([e,f]))
det=lambda u,v:S.Matrix.hstack(u,v).det()
F=det(u-w,v-w)
D0=det(u,v)
assert det(-u,v-u)==-D0 and S.expand(det(w-u,v-u)+F)==0
assert all(S.cancel(x)==0 for x in
           (-u+(w-u)/lm)+((1+lm)*u-w)/lm)
print('PASS: guarded (degree nine, quartic, quartic) paired-final scalar reduction')
