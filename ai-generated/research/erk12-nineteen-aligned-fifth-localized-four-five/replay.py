"""Independent exact scalar replay for the weighted localized inlet."""
from sympy import cancel, diff, symbols

x, p, u, t, m = symbols("x p u t m")
D = (m+1)*p-(m+3)*u
lam = (m+1)*p/(m+3)
ar = ((m+3)*t-(m+1)*p)/(t*D)
delta = 1-lam/t
l = 1/t + (m+3)*(x-t)/(t*D)
q = cancel((t-p)/(m+3) +
           (x-t)*(-ar*u*(u-p)/(m+3)-(t-p)/(m+3))/(u-t))
rho = (m+3)*((m+3)*x-2*p)/(2*p*p*(m+1))
k = -(m+3)**3/(2*p*p*(m+1))
v_nominal, v_head = (x-p)*(x-lam), (x-p)*delta
va_nominal, va_head = x*(x-p)**2/(m+3), (x-p)*q
t_nominal, t_head = x-p, (x-p)*l
ta_nominal = x*x/(m+2)-p*x/(m+1)
quad = (m+2)*(m+3)*x*x - 2*(m+2)*(m+4)*p*x + (m+3)*(m+4)*p*p

def same(a, b):
    assert cancel(a-b) == 0, (a,b)

same(l.subs(x,t),1/t)
same(l.subs(x,u),-ar)
same(q.subs(x,0),2*p*u/((m+3)*D))
same(q.subs(x,p),-(m+1)*p*(p-t)*(p-u)/(t*(m+3)*D))
same(m*va_nominal+x*diff(va_nominal,x), x*v_nominal)
same(m*ta_nominal+x*diff(ta_nominal,x), x*t_nominal)
same(t_nominal, rho*v_nominal+k*va_nominal)
same(t_head, rho*v_head+k*va_head)
same(rho - ta_nominal/va_nominal,
     x*(m+3)*quad/(2*p*p*(x-p)**2*(m+1)*(m+2)))
same((2*(m+2)*(m+4)*p)**2 -
     4*(m+2)*(m+3)*(m+3)*(m+4)*p*p,
     -4*(m+2)*(m+4)*p*p)
ratio = -(m+3)*q/(x*(x-p))
same(ratio*v_nominal+v_head,
     2*(m+1)*p*p*(x-t)*(x-u)/(x*t*(m+3)*D))
print("Exact weighted inlet interpolation and positive quadratic verified.")
