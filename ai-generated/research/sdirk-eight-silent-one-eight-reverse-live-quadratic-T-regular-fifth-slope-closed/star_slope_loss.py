"""Actual star fifth lost both amplitude slopes; do not assume its h is nonzero."""
from fifth_graph import *
from flint import fmpq_poly

def unip(F):
    assert all(not(e[0] or e[1] or e[3] or e[4] or e[5]) for e in F.to_dict())
    return fmpq_poly([cz(F,2,j).to_dict().get((0,0,0,0,0,0),Q(0)) for j in range(F.degrees()[2]+1)])

def raw_loss():
    (E,G,PA,PT,Q5,J,Cross),(A,B,m,ha,hb,H4,D,RA,RT,ellY,A1,B1)=geometry('star')
    assert RA==RT==Q(1,4) and not Cross
    assert J==yy/2-3*ss/4+Q(1,4)
    y0=(3*ss-1)/2
    D2,D1=cz(D,4,2),cz(D,4,1)
    assert rd(4*PA+(ss+yy)*D2+D1)==0
    q2,q1=map(unip,(D2,D1))
    assert q2.gcd(q1)==1
    Sn=rd(D2-2*D1);Sd=rd(5*D2)
    assert rd(Az(PA,5,y0)*(-8))==rd(Sd*ss-Sn)
    Er=Az(E,5,y0)
    m=Er.degrees()[4]
    Ga=rd(sum((rd(cz(Er,4,j)*Sn**j*Sd**(m-j)) for j in range(m+1)),zY))
    F=unip(Ga)
    print('exact star total slope-loss s-n/d γ',unip(Sn),unip(Sd),'gamma degree',F.degree(),
          'factors',[(p.degree(),e,str(p)) for p,e in F.factor()[1]],flush=True)
    return F,unip(Sn),unip(Sd),D,H4

if __name__=='__main__':raw_loss()
