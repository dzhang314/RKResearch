"""Five exact hidden-grade-one gates in the true earlier weighted taps."""
import sympy as S
F=S.factor
Q=S.Rational
s,t,u,m,p,L=S.symbols("s t u m p L")
def eq(a,b=0):
    assert F(a-b)==0, (a,b)
def line(x,y,rx,ry,z):
    return F((rx*(y-z)+ry*(z-x))/(y-x))
def twotap(X,U,V):
    b=F((V-U)/(X-1))
    return F(U-b),b
def test(f,j,z,det,zero):
    eq(S.diff(f,m)*S.diff(j,p)-S.diff(j,m)*S.diff(f,p),det)
    eq(j.subs(z,0),zero*p)
# At A, D_A=-lambda_A, g_A=-lambda_A/2, h_A=0.
# Contiguous mate: g_pool=L/2, h_pool=-L, g=lambda/2+D on the pair.
a0,b0=S.symbols("a0 b0")
eq((a0-L/2).subs(a0,L),L/2)
eq((-a0).subs(a0,L),-L)
gs=s*(2-s)/2
fs=s-s**3/3
ms=s/2-2*gs
a,b=twotap(s,t*m,t**2*m/2+p)
eq(a+b,t*m); eq(a+s*b,t**2*m/2+p)
f=a+s**2*b-t**3*m/3-line(1,s,Q(4,3),fs/gs,t)*p
j=a/2-2*p+gs*b-line(1,s,-1,ms/gs,t)*p
test(f,j,t,-t*(s-t)**2*(t-1)/(3*(s-2)),-s*(s-1)/(2*(s-2)))
# Exactly one singleton before the mate.
k=2/(s-2); pa,pb=S.symbols("pa pb")
orig=(pa+pb-L,-pa-k*(pa+s*pb-L/2))
eq(S.det(S.Matrix([[S.diff(v,x)for x in (pa,pb)]for v in orig])),
   -s/(s-2))
so=S.solve(orig,[pa,pb])
pa,pb=F(so[pa]),F(so[pb])
eq(pa,L*(2*s-1)/s); eq(pb,-L*(s-1)/s)
p1=F((pa+s*pb-L/2)/L)
eq(p1,-(s-2)*(2*s-1)/(2*s))
fp=F((pa+s**2*pb-L/3)/L)
jp=F((-pa/2+gs*pb)/L)
f=a+s**2*b-t**3*m/3-line(1,s,fp/p1,fs/gs,t)*p
j=a*p1+k*(p1+Q(1,2))*p+gs*b-line(1,s,jp/p1,-s/(2*gs),t)*p
test(f,j,t,-s*t*(s-t)*(t-1)**2/(3*(2*s-1)),-(s-1)/(2*(2*s-1)))
# s=2: g=D/2; h is the live primary.
a2,b2=twotap(2,t*m,t**2*m/2)
am,bm=twotap(2,L,L/2); eq(am,3*L/2); eq(bm,-L/2)
p1=Q(-3,2); fs2=fs.subs(s,2); hs2=Q(-2)
fp=Q(3,2)+4*Q(-1,2)-Q(1,3)
jp=hs2*Q(-1,2)
f=a2+4*b2-t**3*m/3-line(1,2,fp/p1,fs2/hs2,t)*p
j=p1*a2+p1*p+hs2*b2-line(1,2,jp/p1,0,t)*p
test(f,j,t,2*t*(t-2)*(t-1)**2/9,-Q(1,6))
# Two or more singletons before mate, or a retained-contact donor.
a,b=twotap(s,t*m,t**2*m/2+p)
ratio=-t*(s-2)*(2*s-t)/(2*s)
eq(-a-k*p,(-S.diff(a,p)-k)*(p-ratio*m))
eq(-S.diff(a,p)-k,-s/((s-1)*(s-2)))
at,bt=[F(x.subs({p:ratio,m:1}))for x in (a,b)]
eq(at,t*(2*s-t)/s); eq(bt,-t*(s-t)/s)
ft=F(at+s**2*bt-t**3/3)
jt=F(-at/2+gs*bt)
def two_last(A,B,x,y):
    c=F((B-x*A)/(y-x))
    return F(A-c),c
a=-k*p
b,c=two_last(u*m-a,u**2*m/2+p-a,s,t)
eq(a+b+c,u*m); eq(a+s*b+t*c,u**2*m/2+p)
f=a+s**2*b+t**2*c-u**3*m/3-line(s,t,fs/gs,ft/ratio,u)*p
j=-a/2+gs*b+ratio*c-line(s,t,-s/(2*gs),jt/ratio,u)*p
test(f,j,u,-s*u*(s-u)*(t-u)**2/(3*(2*s-t)),-t*(s-t)/(2*(2*s-t)))
a2,b2=twotap(2,t*m,t**2*m/2)
ratio2=t*(t-4)/2; eq(-a2,ratio2*m)
ft2=F((a2+4*b2-t**3*m/3).subs(m,1))
jt2=F((-2*b2).subs(m,1))
a=-p
b,c=two_last(u*m-a,u**2*m/2-a,2,t)
eq(a+b+c,u*m); eq(a+2*b+t*c,u**2*m/2)
f=a+4*b+t**2*c-u**3*m/3-line(2,t,fs2/hs2,ft2/ratio2,u)*p
j=-2*b+ratio2*c-line(2,t,0,jt2/ratio2,u)*p
test(f,j,u,-2*u*(t-u)**2*(u-2)/(3*(t-4)),-t*(t-2)/(2*(t-4)))
print("Hidden grade-one actual taps, three live pivots, five determinants and five zero-clock coefficients")
