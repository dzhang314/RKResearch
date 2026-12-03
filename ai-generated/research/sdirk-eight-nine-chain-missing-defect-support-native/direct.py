"""Evaluate original ordinary and signed quadratic defects, not their formula alone."""
from fractions import Fraction as Q
from itertools import product

def mv(A,v):return [sum(a*x for a,x in zip(row,v))for row in A]
def trans(A):return list(zip(*A))
def mul(x,y):return [a*b for a,b in zip(x,y)]
def twice_defect(A,c,z):
    # Forward A,z=1,c ; dual A^T,z=b,cbar=1-c. No normalization.
    return [2*a-b for a,b in zip(mv(A,mul(c,z)),mul(c,mul(c,z)))]
def diagonal(g,t,i):return g*g+i*t*(2*g-t)
count=sparse=0
for g,t,k in product([Q(0),Q(2,3),Q(-3,2)],[Q(-1),Q(0),Q(5,7)],range(5)):
    z=[Q((-1)**i*(i+1),1+i%2)if i<k else Q(0)for i in range(4)]
    M=[[t*z[i]/z[j]if j<i and z[j] else Q(i-2*j+1,3)if j<i else 0 for j in range(4)]for i in range(4)]
    h=[j*t for j in range(4)]; V=mv(M,z);Y=mv(M,V);assert V==mul(h,z)
    D=[g*g*z[i]+2*g*V[i]+2*Y[i]-h[i]*h[i]*z[i]for i in range(4)]
    assert D==[diagonal(g,t,i)*z[i]for i in range(4)]
    count+=1;sparse+=any(x==0 for x in z)
print(f'{count} original strict-window identities, including {sparse} zero-seed profiles and arbitrary shifts.')
total=0;masks=set()
for g,f,r,mask in product([Q(2,3),Q(-5,4),Q(1),Q(3,7)],[1,2],[1,2],range(16)):
    t,u=g*f,g*r
    N=[[Q(0)]*10 for _ in range(10)]
    for i in range(1,10):N[i][i-1]=Q(2*i+1,13)
    for i in range(1,4):
        for j in range(i):N[i][j]=t
    z=[Q((-1)**(i+mask)*(i+mask+2),i+1)for i in range(4)]
    b=[Q(0)if mask>>i&1 else Q((-1)**i*(i+1),mask+1)for i in range(4)]+[Q(0),Q(0)]+list(reversed(z))
    for i in range(4):
        for j in range(i):N[9-j][9-i]=u*z[i]/z[j]
    for i in range(6,10):N[i][0]=1-2*g-(9-i)*u-sum(N[i][1:])
    A=[[N[i][j]+(g if i==j else 0)for j in range(10)]for i in range(10)]
    c=mv(A,[1]*10);bar=[1-x for x in c]
    assert all(N[i][i-1]for i in range(1,10))
    assert c[:4]==[g+i*t for i in range(4)]and bar[6:][::-1]==[g+i*u for i in range(4)]
    assert mv(trans(N),b)[6:]==[(bar[i]-g)*b[i]for i in range(6,10)]
    d=twice_defect(A,c,[1]*10);v=twice_defect(trans(A),bar,b)
    assert d[:4]==[(i+1 if f==1 else 1)*g*g for i in range(4)]
    assert v[6:][::-1]==[(i+1 if r==1 else 1)*g*g*z[i]for i in range(4)]
    assert all(d[:4])and all(v[6:])
    front_detect=mul(d[:4],b[:4])
    assert [i for i,x in enumerate(front_detect)if not x]==[i for i in range(4)if mask>>i&1]
    masks.add(mask);total+=1
print(f'{total} literal ten-row tables, both shifts at both ends; all {len(masks)} individual early-weight zero masks.')
print('D2=2*A*c-c^2 and signedSecond=2*A^T*((1-c)*b)-(1-c)^2*b checked before recentering; no global detection or order assumption for fixtures.')
