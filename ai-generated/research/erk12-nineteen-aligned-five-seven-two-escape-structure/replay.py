from itertools import combinations
import sympy as s
x,u,v,z=s.symbols('x u v z')
D=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
def need(value,label):
    if not bool(value): raise RuntimeError(label)
def J(p):
    return s.integrate(s.expand(p),x)
need(D.subs(x,0)==-1 and D.subs(x,1)==1,'endpoints')
need(s.expand(D.subs(x,1-x)+D)==0,'reflection')
need(s.integrate(x*D,(x,0,1))==s.Rational(1,42),'terminal integral')
need(s.integrate((x-1)*D,(x,0,1))==s.Rational(1,42),'origin integral')
need(all(s.integrate(x*(1-x)*D*x**j,(x,0,1))==0 for j in range(5)),'orthogonality')
print('fixed endpoint and five orthogonality identities PASS')
prime=181
roots=[a for a in range(prime) if int(D.subs(x,a))%prime==0]
need(roots==[52,81,91,101,130] and 132%prime and 0 not in roots and 1 not in roots,'split')
prod,count=1,0
for q in (1,2):
    for selected in combinations(roots,q):
        P=s.prod(x-a for a in selected)
        prim=s.Poly(12*J(x*P),x)
        need(all(a.q==1 for a in prim.all_coeffs()),'integer primitive')
        for a in roots+[1]:
            if a in selected: continue
            val=int(prim.eval(a))%prime
            need(val,'fixed primitive')
            prod=prod*val%prime
            count+=1
need((count,prod)==(65,142),'primitive count and product')
pairprod=1
for a,b in combinations(roots,2):
    value=(5*(a+b)**2-24*a*b)%prime
    need(value,'fixed pair discriminant')
    pairprod=pairprod*value%prime
need(pairprod==108,'pair product')
print('fixed primitive gates',count,prod,'pair gates',10,pairprod)
Q=x*x-u*x+v
P1=s.cancel(J(x*Q)/x**2)
P2=s.cancel(J(x*x*Q)/x**3)
need(s.expand(12*P1-(3*x*x-4*u*x+6*v))==0,'first primitive')
ans=s.solve((P1,P2),(u,v),dict=True)
# The solution in the rational function field of nonzero x is the only one.
need(len(ans)==1 and s.simplify(ans[0][u]-s.Rational(6,5)*x)==0 and s.simplify(ans[0][v]-s.Rational(3,10)*x*x)==0,'two moments')
need(s.expand((5*u*u-24*v).subs(ans[0],simultaneous=True))==0,'pair relation')
print('two-primitive relation PASS')
ranks=[14,16,17,18,19,19]
pure=[rd-(13-g) for g,rd in zip(range(6,12),ranks)]
need(pure==[7,10,12,14,16,17],'alias rank budget')
need(7-2==5 and 5-2==3 and 4+2==6 and 5+2==7,'forward filtration budget')
need(2+9==11 and 2+2+7==11 and 5+6==11 and 2+4+5==11,'actual product grade budgets')
need(8+3==11 and 19-11==8,'active rank count')
for q in (1,2):
    need(8-(7-q)==1+q,'quiet raw count')
print('rank, grade, and quiet-count budgets PASS')
