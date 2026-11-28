"""The actual noncubic star shared fifth fixes y=(3s-1)/2 and a true geometric M=0."""
from fifth_hole import *
from fifth_graph import geometry,Az,ss,yy,rd

def shrink(F):
    assert all(not e[5] for e in F.to_dict())
    return C.from_dict({e[:5]:v for e,v in F.to_dict().items()})

@lru_cache(None)
def new():
    G,U=model()
    (E,T,PA,PT,Q5,J,RS),(A,B,m,ha,hb,H4,D,RA,RT,ellY,*more)=geometry('star')
    y0=(3*ss-1)/2
    assert RA==RT==Q(1,4) and not RS and rd(2*J)==yy-Q(3,2)*ss+Q(1,2)
    P=rd(E*Az(H4,4,yy)-(yy-A)*(yy-B)*(yy-ss)*PA)
    M=shrink(Az(P,5,y0))
    y=(3*s-1)/2
    TT=at(G,3,y)
    rows=tuple(tuple(at(V,3,y) for V in W) for W in U)
    assert M.degrees()[2:]==(4,0,6) and TT.degrees()[2:]==(20,0,10)
    print('exact noncubic true-h5=0 geometric and guarded amplitude parents',
          M.degrees()[2:],TT.degrees()[2:],flush=True)
    w=lambda P,d:max(g-d*s for _,_,g,r,s in P.to_dict())
    cap=min((10*w(M,j)+6*w(TT,j)+60*j,j) for j in range(-10,11))
    assert cap==(160,0)
    print('cell degree in gamma theoretical',cap,flush=True)
    return M,TT,rows
if __name__=='__main__':new()
