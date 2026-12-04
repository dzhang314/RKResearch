from intergeo import *
args=I('.411','.946945585050037','.05773189','.83844305')
a,b,ea,wa,la,gf,B5,kap,C4,d6,term,u6,kpoly,lpoly,der=[args[k]for k in ('al','be','ea','wa','la','gf','B5','kap','C4','d6','term','u6','ks','ls','der')]
rf=[rt(C4,q)for q in ('.13448641050','.73932929324','.89265108368')]+[d6];rough=old+[a*s,b*s]+rf+term;G6=hull0(rough);m=Z
def rg(z):return z,kap*qm(z)**3/nz(pm(z)*G6.derivative()(z)),(z-eta)*fish(z),fish(z)
def U(z,co=O):return z,co*omega(z),Z,Z
def gen(frac=O/2):
 hide=oldmark[1]*s**4
 rows=[U(Z,1-frac),(s*u,Z,hide,hide/nz(s*u-eta)),rg(old[0]),rg(old[1]),rg(old[2]),U(s),rg(a*s),rg(b*s)]+[rg(z)for z in rf[:3]]+[U(n),rg(d6),rg(term[4]),U(Z,frac)]+[rg(z)for z in reversed(term[:4])]+[U(O)]
 c,bw,f,g=map(list,zip(*rows));return c,bw,f,g,[Z,s**3*u**3/6]+[Z]*18
