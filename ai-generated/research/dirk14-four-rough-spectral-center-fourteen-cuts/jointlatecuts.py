from joint8cert import *
def latecuts(g):
    z=g['z'];D=g['D'];v=g['v'];pd=g['pd'];p=g['pc'];ev=g['e'];cs=[hull(z[:j]+z[j+1:])for j in range(4)]
    def op(q):w=pri(q);return [pp(w,O)-pp(w,t)for t in z]
    def anchored(e):q=inter(z,e);return add(q,p,-pp(q,O)/pp(p,O))
    co=[Z]*5
    for j in range(4):
        w=op(anchored([x*y[j]for x,y in zip(ev,cs)]))
        for t,e,d,xx in zip(z,ev,pd,w):
            k=xx/(e*d);co[j]-=k*t;co[j+1]+=k
    check([co[4]],'1e-109');nz(co[3]);a=rt(P(co[:4]),'.18','.195',700);nz(P(co[:4]).derivative()(a));e1=[q/(a-t)for q,t in zip(ev,z)];h=[1/((t-O)*d)for t,d in zip(z,pd)];tau=dot(e1,h);nz(tau)
    cc=[Z]*5
    for j in range(4):
        q=[x*y[j]for x,y in zip(e1,cs)];bs=dot(q,h);qq=[tau*f-bs*e for f,e in zip(q,e1)];pi=inter(z,qq);check([pp(pi,O)],'1e-108');w=op(pi)
        for t,e,d,xx in zip(z,e1,pd,w):
            k=xx/(e*d);cc[j]-=k*t;cc[j+1]+=k
    check([cc[4]],'1e-95');print('cost-four/grade-eight cubic and second suffix rough',*[q.str(7)for q in co[:4]],a.str(15));print('cost-three/grade-nine direction coefficient row',*[q.str(10)for q in cc[:4]]);print('quadratic discriminant', (cc[1]**2-4*cc[0]*cc[2]).str(10))
    m=[sum(((O-t)**j/(w*d)for t,w,d in zip(z,e1,pd)),Z)for j in range(6)];mv=M([[m[1],m[2]],[m[2],m[3]]]);nz(mv.det());alpha,beta=mv.solve(M([[m[2]/2],[m[3]/3]])).entries();nz(beta);nz(O-beta);b=O+alpha/beta
    check([m[i+1]/(i+1)-alpha*m[i]-beta*m[i+1]for i in range(1,5)]+[pp(cc,b)],'1e-98');print('two-step integration-by-parts fit, third late rough',alpha.str(13),beta.str(13),b.str(15))
    return locals()
if __name__=='__main__':latecuts(center8()[0])
