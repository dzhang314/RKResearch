"""Actual six-receiver depth-four equations and a genuine high late tap."""
from fractions import Fraction as F
from head import I,ev,ip,mul,nodal,boxes,L
from verify import masses,Qcoef,deriv,dot,det3,norm_rank

def pilot(Y,lam,Q,fold,order,rho,r):
    assert len(order)==6 and sorted(order)==[j for j in range(1,8)if j!=fold]
    u,v,e=Y[rho],Y[r],1-Y[fold]
    y=[Y[i]for i in order];x=[1-t for t in y]
    w=[lam[i]for i in order];l=y[0]
    sy=nodal([0,u,v])
    C=[0,-u*v/3,(2*v-u)/6]
    P=nodal([0,u]);c0=v*(v-u)/4
    Ra=[0]+[1/(lam[j]*Y[j]*(1-Y[j])*ev(deriv(Q),Y[j]))for j in range(1,8)]
    k=-ev(ip(sy),l)/Ra[order[0]]
    S=[ev(sy,t)for t in y]
    # The extension to the folded abscissa here is for RHS algebra only,
    # not an actual additional stage defect or a transmitting probe.
    F0={j:[Y[j]*ev(sy,Y[j]),ev(C,Y[j]),c0*ev(P,Y[j])+k*Ra[j]]for j in range(1,8)}
    base=F0[order[0]]
    D=[[a-S[j]/S[0]*b for a,b in zip(F0[order[j]],base,strict=True)]for j in range(1,5)]
    gu=[0]+[w[j]*(ev(ip(sy),y[j])+k*Ra[order[j]])/S[0]for j in range(1,6)]
    M1=-1/Q[0]
    c=Y[fold]
    direct_m1=sum(lam[i]*Ra[i]*(1-Y[i])*(c-Y[i])/c for i in order)
    direct_me=sum(lam[i]*Ra[i]*(1-Y[i])*Y[i]/(e*c) for i in order)
    def rhs(h):
        q=ip(h);h1=ev(q,1)
        A=dot([ev(h,t)for t in x],gu)
        v=[sum(lam[j]*ev(q,1-Y[j])*F0[j][i]for j in range(1,8))-A*base[i]for i in range(3)]
        v[2]-=k*M1*h1
        # Separate actual midpoint/pilot term and parent boundaries,
        # before their exact partial fraction simplification.
        direct=sum(lam[j]*ev(q,1-Y[j])*c0*ev(P,Y[j])for j in range(1,8))
        direct+=k*sum(lam[j]*ev(q,1-Y[j])*Ra[j]for j in order)-A*base[2]
        direct-=k*(direct_m1*h1+direct_me*ev(q,e))
        return v,direct
    hp=[]
    for i in range(2,6):
        h=nodal([0,1,e]+[x[j]for j in range(2,6)if j!=i])
        s=1/ev(h,x[i])
        hp.append([a*s for a in h])
    pairs=[rhs(h)for h in hp]
    T=[a for a,b in pairs]
    gate=[D[0][0]*T[0][1]-D[0][1]*T[0][0],
          D[0][0]*T[0][2]-D[0][2]*T[0][0],
          det3([D[0],D[1],T[1]])]
    return dict(D=D,T=T,C=hp,gate=gate,x=x,y=y,w=w,S=S,sigma=sy,k=k,e=e,Ra=Ra,
                F=F0,gu=gu,pairs=pairs,high=P,coef=c0,rho=u,r=v,
                m1=direct_m1,M1=M1,me=direct_me,foldR=lam[fold]*Ra[fold])

def verify():
    Q,Y,lam=boxes()
    fold=4; order=(1,2,3,5,6,7)
    p=pilot(Y,lam,Q,fold,order,7,5)
    D=p['D'];C=p['x']; e=p['e'];S=p['S']; y=p['y']
    assert all(q.sign()for q in (S[0],p['k'],D[0][0],D[0][0]*D[1][1]-D[0][1]*D[1][0],det3(D[:3])))
    B=[a[2]-b for a,b in p['pairs']]
    B.extend([p['m1']-p['M1'],p['me']+p['foldR']])
    assert all(v.l<=0<=v.u for v in B)
    P=nodal([0,1,e]);pairs=[(i,j)for i in range(2,6)for j in range(1,i)]
    mat=[]
    for k in range(4):
        v=[F(0)]*k+P
        hh=[ev(v,z)for z in C]
        for j in range(3):mat.append([hh[i]*D[l-1][j]for i,l in pairs])
    assert (len(mat),len(mat[0]))==(12,10) and norm_rank(mat,9)==9
    # One actual last-row tap remains. Pay all three depth-four vectors
    # after setting the fourth free column to one.
    Q=[[D[j][i]for j in range(3)]for i in range(3)]
    rhs=[-a for a in D[3]]
    det=det3(Q)
    tap=[]
    for i in range(3):
        mat=[[rhs[k]if j==i else Q[k][j]for j in range(3)]for k in range(3)]
        tap.append(det3(mat)/det)
    tap.append(I(1))
    d0=-dot(tap,S[1:5])/S[0]
    taps=[d0]+tap
    y2s=[t*t*s for t,s in zip(y[:5],S[:5],strict=True)]
    c=dot(taps,y2s)
    assert c.sign()
    v=[L(I(3),[F(0)]*k+P)for k in range(3)]
    evs=[ev([F(0)]*k+P,C[-1])for k in range(3)]
    assert any((v[i]*evs[j]-v[j]*evs[i]).sign()for i in range(3)for j in range(i+1,3))
    print('actual six-active-site depth-four matrix: 12 equations, 10 variables, rank 9')
    print('all original pivot guards and moved parent boundary identities checked')
    print('actual last tap response to genuine Y²σ clock-prefixed test:',c)
    print('last actual forward scalar evaluation nonzero on genuine H_6 at theta=3')
    print('center three gates (not paid here):',p['gate'])
    print('PASS: moving pilot leaves one genuine high tap, not a folded-row gauge')
if __name__=='__main__':verify()
