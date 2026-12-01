"""Outward affine rank certificate for the four compatible fixed scalar chronologies."""
import sys
from pathlib import Path
wit=Path(__file__).resolve().parents[1]/'erk12-twenty-f10-r4-eight-offmesh-eleven'
sys.path.insert(0,str(wit))
from scalar import certify,qr
from literal import O,Z,PAIRS,cardinal,ainv,zeros,mat,acol,dot

TICKETS=[
    ((4,5,1,0,2,3),(16,15,0,3,12,1,13,4,10,2,5,8,11,7),'2.22e-8','2.23e-8'),
    ((5,4,1,0,2,3),(16,0,15,3,12,1,13,8,11,2,5,14,4,7),'-8.41e-8','-8.40e-8'),
    ((4,5,1,0,3,2),(16,15,0,3,12,1,13,4,10,9,8,11,2,7),'-4.15e-10','-4.14e-10'),
    ((5,4,1,0,3,2),(16,0,15,3,12,1,13,8,10,11,5,2,4,7),'-1.15e-9','-1.14e-9'),
]

def eval_ticket(data,ticket):
    c0,eps,u,*asc=data
    order,rows,lo,hi=ticket
    y=[asc[i]for i in order];x=[1-z for z in y]
    mu=cardinal([Z]+asc+[O]);w=[mu[i+1]for i in order]
    assert all(m>0 for m in mu)
    a=1-u
    H=[ww*z*(z-1)*(2*z-1)*(z*(1-z)-a*(1-a))for z,ww in zip(x,w)]
    U=[[ww*z*(z-1)*(z-a)*z**i for z,ww in zip(x,w)]for i in range(4)]
    M=[];R=[]
    for h,ds in [(h,range(1,5))for h in U]+[(H,(5,))]:
        for d in ds:
            M.append([h[i]*y[j]**d for i,j in PAIRS])
            R.append(dot(h,[z**(d+1)/(d+1)for z in y]))
    indices=[j for j in range(15)if j!=1]
    F=ainv([[M[i][j]for j in indices]for i in rows],
           [[R[i],-M[i][1]]for i in rows])
    F.insert(1,[Z,O])
    g0=[zeros(6)for _ in range(6)];g1=[zeros(6)for _ in range(6)]
    for (i,j),(z,w) in zip(PAIRS,F,strict=True):g0[i][j]=z;g1[i][j]=w
    Ch=mat(acol(g0),H)
    affine=[]
    for n in (1,2):
        vals=[z**n for z in y]
        delta=[v-z**(n+1)/(n+1)for v,z in zip(mat(g0,vals),y)]
        affine.append((dot(Ch,delta),dot(Ch,mat(g1,vals))))
    (a0,a1),(b0,b1)=affine
    det=a0*b1-b0*a1
    assert qr(lo)<det<qr(hi)
    print('chronology',order,'actual affine determinant in',lo,hi)

if __name__=='__main__':
    x=certify(wit/'scalar_ticket.json')
    for y in TICKETS:eval_ticket(x,y)
