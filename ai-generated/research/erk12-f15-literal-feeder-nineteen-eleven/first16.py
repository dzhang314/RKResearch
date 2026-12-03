"""A true profile-rank distinction at the old h and raw b clock."""
from tableau import build,rank,nz,Z,ar
from rooted import graft,multi,phi_stage,phi_vec

def check(name,en,ph):
    A,b,(D,q,old,mu,U,LP,raw,lam,Vs,Us,B)=build()
    p=ph(A)
    rows=[p(t)[:16]for layer in en(8)[1:]for t in layer]
    rk=rank(rows)
    assert rk==16
    def idf(t):return p(t)[16]-p(t)[11]
    for seq in en(8)[1:]:
        for t in seq:assert 0 in idf(t)
    # Literal grade-nine difference, despite both copies having the same clock.
    v=(((),)*7,)
    f=nz(idf(v))
    print(name,"full literal first-16 rank through size eight",rk,"; old h and raw b first distinguish at size nine",f.str(22))
if __name__=="__main__":
    check("graft",graft,phi_stage)
    check("multisets",multi,phi_vec)
