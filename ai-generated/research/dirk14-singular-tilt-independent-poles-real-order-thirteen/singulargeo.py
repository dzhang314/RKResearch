from singularscalar import *
eta,zeta=A('-.4'),A('.47');a=A('.411');spec=gg(eta,zeta,a);qm,qb,fish,H3,ea,wa,la,gf,eighth=[spec[k]for k in('qm','qb','fish','H3','ea','wa','la','gf','eighth')];hs=[rt(H3,z)for z in('.13672773','.51049154','.87766905')]+[O];term=[1-d*t for t in hs]+[A('.71')];b=rt(eighth,'-.21556125674');B5=hull0(old+[a*s,b*s]);H5=hull0(term);S1=X-zeta;C3=fit0(zz,[-qm(z)**2*S1(z)/nz(omega(z)*pm.derivative()(z)*B5(z)*H5(z))for z in zz]);kap=A('1e-12');C4=pm+kap*C3
def rough(z,G):return z,kap*qm(z)**2*S1(z)/nz(pm(z)*G.derivative()(z)),lam*pm(z),fish(z)
def U(z):return z,omega(z),Z,Z
fresh=[rt(C4,z)for z in('.29131941','.51582405','.81002668','.94151124')];roughset=old+[a*s,b*s]+fresh+term;G=hull0(roughset)
def gen():
 hide=oldmark[1]*s**4;rg=lambda z:rough(z,G);rows=[U(Z),(s*u,Z,hide,hide/nz(s*u-eta)),rg(old[0]),rg(old[1]),rg(old[2]),U(s),rg(a*s),rg(b*s)]+[rg(t)for t in fresh[:3]]+[U(n),rg(fresh[3]),rg(term[4]),U(m)]+[rg(t)for t in reversed(term[:4])]+[U(O)]
 c,w,f,g=map(list,zip(*rows));return c,w,f,g,[Z,s**3*u**3/6]+[Z]*18
