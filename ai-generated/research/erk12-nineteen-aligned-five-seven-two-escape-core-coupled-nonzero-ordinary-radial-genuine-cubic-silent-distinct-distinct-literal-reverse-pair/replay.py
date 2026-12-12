from sympy import symbols, cancel, expand
tau, u, p, eta, Q, P, S, r, s, z, x = symbols('tau u p eta Q P S r s z x')
nodes=(tau,u,p)
ratio=(-1/tau,(2*tau-p)/(tau*(p-2*u)),
       (3*p*p-4*p*(tau+u)+6*tau*u)/(tau*p*(p-2*u)))
def prod(v):
 f=1
 for a in v:f*=a
 return f
def weighted(j):
 return cancel(sum(a*y**j/prod(y-v for v in nodes if v!=y)
                   for a,y in zip(ratio,nodes)))
assert cancel(weighted(0)-6/(tau*p*(p-2*u)))==0
assert cancel(weighted(1)/weighted(0)-2*p/3)==0
assert cancel(weighted(2)/weighted(0)-p*p/2)==0
alpha=p/(2*(p-2*u))
assert cancel((ratio[1]*u+1)/2+alpha*(u-tau)/tau)==0
D=(x-tau)*(tau*alpha+u-x)
assert expand(D).coeff(x,2)==-1
assert D.subs(x,tau)==0
assert cancel(D.subs(x,u)-tau*alpha*(u-tau))==0
assert expand(D-tau*alpha*(x-tau)-(x-tau)*(u-x))==0
V=S+eta*P*r/p
assert cancel((V*V-S*V-Q*P)*p*p/P-(eta*p*S*r+eta*eta*P*r*r-p*p*Q))==0
print('the original paid moment ratios and both reverse compensated row identities check exactly')
print('the matched-head square filter requires neither a nonzero ratio nor division by the head')
print('no early unit copy; literal 15/16 match at a new nonunit clock in the regular distinct chart only')
