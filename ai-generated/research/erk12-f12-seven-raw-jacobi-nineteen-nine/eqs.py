"""The two actual low-contact pulls and original shared donor condition."""
def values(r,u,th,x,y,o):
    # Work in original, physical clocks throughout.
    G=lambda z:z*(z-r)*(z-u)
    def mons(z):
        return [z**(i+4)/(i+4)-(r+u)*z**(i+3)/(i+3)+r*u*z**(i+2)/(i+2) for i in range(3)]
    m=mons(x);n=mons(y)
    aa=(12*th*th-45*th+40)/(15*(th-2)**2)
    bb=2/th
    q=th*aa
    omega=q**3*(3*q*q-15*q+20)/16
    a=r*aa;b=r*bb
    pull0=m[2]-(a+b)*m[1]+a*b*m[0]
    pull1=G(a)*(m[1]-a*m[0])-omega*G(b)*(m[1]-b*m[0])
    shared=m[0]*n[1]*x*x+m[1]*n[2]+m[2]*n[0]*x-m[2]*n[1]-m[1]*n[0]*x*x-m[0]*n[2]*x
    return [pull0,pull1,shared],(m[0],G(a)-omega*G(b),q,q-2,a-b)
