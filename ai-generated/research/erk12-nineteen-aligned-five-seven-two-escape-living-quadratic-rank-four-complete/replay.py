from itertools import combinations,permutations
import sympy as S
t,u,p,a,s,r,X=S.symbols('t u p a s r X')
def need(x,label):
    if not bool(x): raise RuntimeError(label)
def ident(x,label):
    need(S.cancel(x)==0,label)
def P(x): return x*x-s*x+r
# Exact cardinal moment calibration.
mom=lambda j:p**(j+1)/S.Integer(j+2)
kap=t*p*p*(p-2*u)/12 # divided by beta_j
at=-1/t
au=(2*t-p)/(t*(p-2*u))
ap=(3*p*p-4*p*(u+t)+6*u*t)/(t*p*(p-2*u))
ident(kap*at-(mom(2)-(p+u)*mom(1)+p*u*mom(0)),'terminal cardinal')
ident(kap*au-(mom(2)-(p+t)*mom(1)+p*t*mom(0)),'middle cardinal')
ident(kap*ap-(mom(2)-(u+t)*mom(1)+u*t*mom(0)),'host cardinal')
Q=lambda z:(t*p*u+((t-p)*(p-2*u)-p*u)*z)/(4*t*(p-2*u))
ident(Q(t)-(t-p)/4,'Q(t)')
ident(Q(u)+au*u*(u-p)/4,'Q(u)')
ident((u-p)*(au*(u-p/2)+1-p/(2*t)),'V(u)')
ident(-4*Q(a)*(a-p/2)/a+(a-p)*(1-p/(2*t))-p*p*(a-t)*(a-u)/(2*a*t*(p-2*u)),'V(a)')
ident(S.integrate(X*(X-p)*(X-p/2),X)/X-X*(X-p)**2/4,'weighted primitive')
print('cardinal, marked-row, and affine calibration identities PASS')
E0=-P(t)*u*(p-2*u)-t*P(u)*(2*t-p)
E1=-P(t)*p*p*(p-2*u)-t*P(p)*(3*p*p-4*p*(u+t)+6*u*t)
E2=-P(t)*a*a*(a-p)*(p-2*u)+t*P(a)*(t*p*u+((t-p)*(p-2*u)-p*u)*a)
F0=p*r-2*r*t+u*(-p*t-2*r+2*s*t)
F1=2*u*(2*p*p*t+p*r-3*p*s*t+3*r*t)-p*(3*p*p*t+p*r-4*p*s*t+4*r*t)
F2=u*(-a*a*p*t-2*a*a*r+2*a*a*s*t+2*a*p*r-a*p*s*t-2*a*r*t+p*r*t)-a*p*(-a*p*t-a*r+a*s*t+p*r-r*t)
for E,F,f in ((E0,F0,t-u),(E1,F1,p-t),(E2,F2,t-a)):
    ident(E-F*f,'ratio factor')
G1=3*p*p-4*p*s+6*r
G2=a*p*p-a*p*s+2*a*r-p*r
H1=(p*p-2*p*s+2*r)*t+p*r
H2=(-a*p+2*a*s-2*r)*t+r*(p-2*a)
G3=r*(p-a)*(p*p-2*p*s+4*r)
ident(S.resultant(F0,F1,u)-t*G1*H1,'first eliminant')
ident(S.resultant(F0,F2,u)-t*G2*H2,'second eliminant')
ident(S.resultant(H1,H2,t)-G3,'final determinant')
print('three exact ratio factors, two eliminants and final determinant PASS')
prime=113
D=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
roots=[x for x in range(prime) if D(x)%prime==0]
need(roots==[7,21,57,93,107] and 132%prime and 0 not in roots and 1 not in roots,'split roots')
prod=[1,1,1]
count=0
for al,ga in combinations(roots,2):
    ss,rr=al+ga,al*ga
    for pp,aa in permutations([x for x in roots if x not in (al,ga)],2):
        gs=[3*pp*pp-4*pp*ss+6*rr,aa*pp*pp-aa*pp*ss+2*aa*rr-pp*rr,rr*(pp-aa)*(pp*pp-2*pp*ss+4*rr)]
        for j,value in enumerate(gs):
            need(value%prime,'fixed gate')
            prod[j]=prod[j]*value%prime
        count+=1
need(count==60 and prod==[83,2,99],'fixed gate products')
print('complete fixed tuples',count,'products',*prod)
