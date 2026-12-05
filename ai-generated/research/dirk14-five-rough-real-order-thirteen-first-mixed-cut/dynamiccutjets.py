chosen=(0,1,2)
from previous10 import *
from itertools import combinations,permutations
def signed_det(a):
    out=a[0][0]*0
    for ii in permutations(range(len(a))):
        p=a[0][0]*0+(-1)**sum(u>v for i,u in enumerate(ii)for v in ii[i+1:])
        for j,k in enumerate(ii):p=p*a[j][k]
        out=out+p
    return out
def eval11(*tab,ret=False):
    z=list(tab[:4]);s,x,y,ww,theta,d,w=tab[4:];T=type(x);o=T(1);n=T(0);H=raw12(*z,o,o,o,o*2,s,x,y,ww,detail=True);g=H['g'];Pp=g['pc'];P1=H['P1'];rs=H['rs']+[H['k']];F=[pp(H['pn'],r)for r in rs];old=[x*r for r in rs];b5=hull(old);jF=pri([n]+H['pn']);rr=[pp(jF,t)/(q*pp(hull(rs[:j]+rs[j+1:]),t))for j,(q,t)in enumerate(zip(F,rs))];pole=x*dot(rr,rs)/sum(rr,n);mu=[o]
    for j in range(1,7):mu.append(j*mu[-1]/(theta+j))
    pb=[]
    for a in reversed(Pp):pb=add(mul(pb,[o,-d]),[a])
    while len(pb)>5:pb=pb[:-1]
    rho=[sum((pb[j]*mu[j-k]for j in range(k+1,5)),n)for k in range(4)];br=dot(pb,mu[1:6]);u=[(o-a)/d for a in z]
    n5=[n,-pp(rho,w)/pp(pb,w)]
    for j in range(1,5):n5.append(w*n5[-1]+mu[j])
    d5=signed_det([[n5[j],mu[j],mu[j+1],n5[j+1]/(j+1)]for j in range(1,5)])
    roughvals=[(t-pole)*pp(rho,uu)/(om*dk*pp(b5,t)*uu*(uu-w))for t,uu,dk,om in zip(z,u,g['pd'],g['w'])];pot=inter(z,roughvals)
    fresh=rootsin(pot,[('.13','.133'),('.4204','.4207'),('.6197','.6201')]);e1,al,b=[fresh[j]for j in chosen];rawd=[uu*(uu-w)*(t-b)/pp(rho,uu)for t,uu in zip(z,u)];D=[q/rawd[-1]for q in rawd]
    G=calc8(*z,*D[:3],b,s,detail=True);p11,xp11,p12,p13,pure=[G[k]for k in ('pi11','xp11','pi12','pi13','pure')];h1,h2,h3=G['mons'];n1,n2,n3=G['N1'],G['N2'],G['N3'];S11,S12,S13=G['S11'],G['S12'],G['S13'];S10=inter(z,[1/((t-al)*nn*kp)for t,nn,kp in zip(z,n1,g['pd'])]);E=G['E'];a11,b11,c12,d13,e13=G['out'][1:6];c10=E(add(xp11,p11,-al),h1,S10)
    cons=[G['out'][0]]+H['out'][-4:]+[br,d5];cuts=[a11,b11,c10,c12,d13,e13]
    if ret:return locals()
    return cons+cuts
