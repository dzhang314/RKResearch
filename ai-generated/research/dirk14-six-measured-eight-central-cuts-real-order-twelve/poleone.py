from systemone import *
def polys():
    X=[Z,O];Y=[-O,O];N=mul(mul(X,Y),[O/5,-O,O]);K=hull(rt0)
    ps=[N,[Z]+N,[Z,-O/180,3*O/180,-2*O/180]]
    qs=[[Z],[Z],Y];bb=[[-18*O/5,18*O/5],[6*O/5,-36*O/5,6*O],[-O/2,3*O/2,-O]]
    return ps,qs,bb,[pri(q)for q in ps],K
def local(x,f):
    ps,qs,bb,jp,K=polys();E=[pp(q,x)+f*pp(r,x)for q,r in zip(ps,qs)];W=[pp(q,x)+f*pp(r,x)for q,r in zip(jp,bb)];return E,W
def earlypole(g,u):
    z,w,D,s=g['z'],g['w'],g['D'],g['s'];p=g['pc'];r0=[s*x for x in rt0];BH=hull(r0+[u]);es=[1/nz(ww*dv*de*pp(BH,t))for t,ww,dv,de in zip(z,w,D,g['pd'])];G=[inter(z,es),inter(z,[t*e for t,e in zip(z,es)])];bins=[('.027','.039'),('.950','.963'),('.596','.608')];ps,qs,bb,jp,K=polys()
    def sys(t,detail=False):
        qb=add(G[1],G[0],-t);ms=rootsin(qb,bins);rows=[]
        for c in ms[:2]:
            x=c/s;f=pp(g['pnormalized'],x);E,W=local(x,f);gg=pp(p,c)/(c-t)*pp(K,x);rows.append((E,W,gg))
        (ea,wa,ga),(eb,wb,gb)=rows;target=[ga*ov-gb*qv for ov,qv in zip(wb,wa)];gate=determinant([ea,eb,target])
        return (gate,ms,qb) if detail else[gate]
    bx,jd,rho,off=contraction(sys,['-.101026086992'],1,radius='1e-132');nz(jd);pole=bx[0];gate,mid,qb=sys(pole,True);nz(qb[3]);check([gate],'1e-92');print('original seventh/eighth-row compatibility root',pole.str(12),'unnormalized derivative',jd.str(10));return pole,mid
