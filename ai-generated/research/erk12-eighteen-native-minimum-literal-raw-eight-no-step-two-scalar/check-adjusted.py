from sympy import expand, symbols

a,z,u,v,d,k,br,bq,bp,q,p,rq,rp,gr,gq=symbols("a z u v d k br bq bp q p rq rp gr gq")
adjust={q:bq-rq*br,p:bp-rp*br,d:(1+rq+rp)*br}
for j in range(3):
    split=(d*z**j+q*u**j+p*v**j).subs(adjust, simultaneous=True)
    needed=br*(rq*(u**j-z**j)+rp*(v**j-z**j))
    assert expand(br*z**j+bq*u**j+bp*v**j-split-needed)==0
assert expand((br*gr+bq*gq).subs({gr:-rq*gq})-(q*gq).subs(adjust))==0
h2=2*d+k*z**2-a**2
h3=3*z*d+k*z**3-a**3
h4=4*z**2*d+k*z**4-a**4
assert expand(h4-2*z*h3+z**2*h2+a**2*(a-z)**2)==0
print("three adjusted moment shifts, normalized K factor, and confluent residual passed")
