"""Direct independent check of the weighted-block reads on literal matrices."""
from fractions import Fraction as Q
from itertools import product

def mv(A,z):return [sum(t*x for t,x in zip(r,z))for r in A]
def had(x,y):return [t*s for t,s in zip(x,y)]
def quad(A,h,z,g,t):
    hz=had(h,z);mz=mv(A,z);Y=mv(A,mz);L=mv(A,had(h,hz));NY=mv(A,Y)
    slope=g*g*(3*t-2*g);feed=4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
    HD=[slope*(a-t)*b-feed*y for a,b,y in zip(h,mz,Y)]
    C=[2*l-n-a*y for l,n,a,y in zip(L,NY,h,Y)]
    return Y,HD,C
tested=hits=holes=0
for g,u,j in product([Q(-5,2),Q(2,3),Q(1),Q(9,7)],[1,2],range(50)):
    t=g*u;h=[i*t for i in range(4)]
    z0=Q(j%4+1,2);a=Q((-1)**j*(1+j%3),3);c=Q(2+j%2,5);d=Q((-1)**(j//2)*(1+j%5),2)
    z1=a*z0/t
    if j%4==0:z2=c*z1/t;z3=d*z2/t;w=t*z3/z1
    else:z2=Q(j%5-2,3);z3=Q(j%3-1,7);w=Q(j%4-2,3)
    z=[z0,z1,z2,z3];N=[[0,0,0,0],[a,0,0,0],[(2*t*z2-c*z1)/z0,c,0,0],[(3*t*z3-w*z1-d*z2)/z0,w,d,0]]
    assert mv(N,z)==had(h,z)
    Y,H,C=quad(N,h,z,g,t);s=g*g*(3*t-2*g);assert s and t
    v2,v3=Y[2]-t*t*z2,Y[3]-3*t*t*z3
    assert (-2*s*v2,-2*s*v3)==(H[2],H[3])
    E={(i,j):N[i][j]*z[j]-t*z[i]for i in range(1,4)for j in range(i)}
    assert E[1,0]==0 and t*E[2,1]==v2 and E[2,0]+E[2,1]==0
    assert 3*t*t*E[3,2]==C[3]+d*v2+t*v3
    assert t*E[3,1]==v3-2*t*E[3,2] and sum(E[3,j]for j in range(3))==0
    if H[2]==H[3]==C[3]==0:
        assert not any(E.values())and all(z);hits+=1
    holes+=not (z2 and z3);tested+=1
print(f'{tested} exact strict-window residual systems; {hits} true local blocks; {holes} arbitrary windows with zero interior seed.')
Ntests=0
for g,u,j in product([Q(-2,3),Q(1),Q(4,7)],[1,2],range(12)):
    t=g*u; z=[Q((-1)**(j+i)*(2+i+(j%3)),1+(i+j)%4)for i in range(4)]
    # Original chronological, ten-stage strict array. Recover ordinary c by its row sum.
    N=[[Q(0)]*10 for _ in range(10)]
    for i in range(1,10):N[i][i-1]=Q(1+(i+j)%3,4)
    for i in range(1,4):
        for k in range(i):N[i][k]=t
    for i in range(4):
        for k in range(i):N[9-k][9-i]=t*z[i]/z[k]
    for i in range(6,10):N[i][0]=1-2*g-(9-i)*t-sum(N[i][1:])
    c=[g+sum(r)for r in N]
    b=[Q(0)]*6+list(reversed(z))
    assert all(N[i][i-1] for i in range(1,10))
    assert c[:4]==[g+i*t for i in range(4)]and [1-c[9-i]for i in range(4)]==[g+i*t for i in range(4)]
    adj=[[N[9-k][9-i]for k in range(4)]for i in range(4)]
    assert mv(adj,z)==had([i*t for i in range(4)],z)
    for A,S in (([r[:4]for r in N[:4]],[Q(1)]*4),(adj,z)):
        Y,H,C=quad(A,[i*t for i in range(4)],S,g,t)
        assert H==C==[0]*4
    assert all(N[i][k]==t for i in range(1,4)for k in range(i))
    assert all(b[i]*N[i][k]==t*b[k]for i in range(6,10)for k in range(6,i))
    Ntests+=1
print(f'{Ntests} literal ten-stage lower triangular controls: ordinary row sums and signed reflected suffix clocks, complete consecutive chain, six silent unrelated original b rows.')
print('Both orientations and all six original tap identities verified; fixtures claim local equations, not HasOrder 8.')
