"""Exact first raw-mass variations from the true old B4 direction, prior to division."""
from bound import *
from moving import lowbasis
def data(emit=False):
    b,th,L,Q4,M,qr=root()
    mu=A(".0001"); C2=poly(list(map(A,(".405","1.21"))),O)
    R6=add(mul(Q4,C2),sc(b["J5"],mu))
    raw4=[qr[0],qr[1],A(".405"),qr[2],qr[3],A("1.21")]
    roots=[]
    for q in raw4:
        lo=Q(q.mid().str(18,radius=False))-Q(".002")
        roots.append(rat_root(R6,lo,lo+Q(".004"),660))
    f0,f1=lowbasis(b["cs"],b["gauss"],Q4)
    B4=add(f0,sc(f1,-2))
    moments=[]
    for j,c in enumerate(roots):
        P=cardinal(roots,j,O)
        m0=I(mul([Z,O,-O],mul(f0,P)),O)
        m1=I(mul([Z,O,-O],mul(f1,P)),O)
        d0=nz((1-c)*val(b["K6"],c))
        der=nz((m0-2*m1)/d0)
        moments.append(der)
    # Even the terminal and old masses are nonzero at the dead-off-unit base.
    ns=[Z]+b["cs"]+roots+[O]
    ep=I(mul([Z,O,-O],mul(b["J5"],b["J5"])),O)
    for j in range(len(ns)):
        p=cardinal(ns,j,O)
        v=I(p,O)+ep*p[-1]
        if 6<=j<12:zr(v)
        else:nz(v)
    if emit: print("all six base off-unit masses exactly dead; original slope along F0-2F1",*[x.str(12) for x in moments])
    if emit: print("all other seven actual output masses live")
    return b,th,Q4
if __name__=="__main__":data(True)
