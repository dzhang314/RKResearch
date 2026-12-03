"""Read the genuine feeder and unpaid size-twelve original rooted combination."""
from tableau import build,dot,ar,nz,zr,val,Z,O
from rooted import phi_vec,density

def main():
    A,b,(D,q,old,mu,U,LP,raw,lam,Vs,Us,B)=build()
    v=phi_vec(A)
    safe=((),)*7
    t=(safe,);u=(t,)
    h2=[val(U["K"],x)*x*x for x in old[-4:]]
    e2=dot(h2,[Vs[j][1]for j in range(2,6)])
    f1=v(t)[16]-val([dot(r,v(t)[:15])for r in D],raw[1])
    f2=v(u)[17]-val([dot(r,v(u)[:15])for r in D],raw[2])
    zr(f1-e2)
    zr(f2-B[2][1]*e2)
    d1=-lam[2]*(1-raw[2])**2/2
    pair=d1*f2
    def defect(t):return dot(b,v(t))-O/density(t)
    r1=defect((u,()))
    r2=defect(u+((),()))
    zr(pair+r1+r2/2)
    nz(e2);nz(pair)
    print("actual safe-eight quadratic mode at feeder b",e2.str(22))
    print("uncancelled original size-twelve signed two-tree residual",pair.str(22))
    print("two original residuals individually",r1.str(22),r2.str(22))
if __name__=="__main__":main()
