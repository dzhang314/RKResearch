"""First p, then actual s, then second p: true pure-cubic old rank release."""
from pathlib import Path
from hashlib import sha256
import os,sys
dep=Path(os.environ.get("RK_DEPENDENT_PACKET",str(Path(__file__).resolve().parent.parent/"erk12-f8-four-shared-dependent-eleven")))
assert sha256((dep/"MANIFEST.sha256").read_bytes()).hexdigest()=="39b87e8043a1bb257183ca57648750aaab04611ede6ed041935ba363121372da"
assert sha256((dep/"ingress.py").read_bytes()).hexdigest()=="aa3dd394fd93f070562eb5b211c5a16226447165b86e72883303850c2498d837"
sys.path.insert(0,str(dep))
from ingress import *

def ingress_split():
    pq,aq,bq,sq,tq,rq=Q(13,50),Q(1,25),Q(13,100),Q(24,25),Q(29,50),Q(37,50)
    a,b,s,t=aq/pq,bq/pq,sq/pq,tq/pq
    xx=s*b*(a-b)/(s*(a*a-2*a)+3*a*a)
    assert xx==Q(117,179)
    Lo=construct(a,b,t,xx)[0][:5]
    c=sumr(Lo);d=[dot(row,c)-z*z/2 for row,z in zip(Lo,c)]
    cd=[q*z for q,z in zip(c,d)];cp=[z**3 for z in c]
    P4=[v[:4]for v in [[O]*5,c,[z*z for z in c],d]]
    assert rank(P4)==4
    Srow=sol(P4,[s,s*s/2,s**3/3,Z])
    evalS=sol(P4,[O,s,s*s,Z])
    bP=add(sc(pad(Lo[3],5),Q(1,2)),pad(Lo[4],5),Q(1,2))
    oldP=[dot(bP,cp)-O/4,dot(bP,cd)]
    oldS=[dot(Srow,cp)-s**4/4,dot(Srow,cd)]
    assert oldS==[Q(-15482880,828269),Z]
    actS=[s**3-dot(evalS,cp),-dot(evalS,cd)]
    gm=-oldP[1]/actS[1]
    assert gm==-Q(455,2304)!=Z and actS[1]!=Z
    newP=add(oldP,actS,gm)
    assert newP==[Q(-101605,19604),Z]
    n=17;slots=[0,1,2,6,8,9,10];is0=7
    raw_base=[extend([cast(pq*v)for v in row],n)for row in Lo[:3]*2]
    raw_base+=[vec([cast(pq*v)for v in Lo[3]],slots[:3],n)]
    raw_base+=[vec([cast(pq*v)for v in Srow],slots[:4],n)]
    pp2=plus([cast(pq*v)for v in Lo[4]],[cast(v)for v in evalS],-cast(2*pq*gm))
    pp2=vec(pp2,slots[:4],n)
    pp2[is0]+=cast(2*pq*gm); raw_base+=[pp2]
    ep=scalar_rule()
    livei=[3,4,5,6,1,2,7,8]
    y=[YY[i]for i in livei];w=[ep[i]for i in livei]
    assert y[:4]==list(map(cast,(pq,tq,rq,sq)))
    p,t,r,s=y[:4]
    R=[AO/(wi*yy*(yy-1)*E(nod(v for j,v in enumerate(y)if j!=i),yy))for i,(wi,yy)in enumerate(zip(w,y))]
    Zp=[v*(t-yy)/(R[0]*(t-p))for v,yy in zip(R,y)]
    Zt=[v*(yy-p)/(R[1]*(t-p))for v,yy in zip(R,y)]
    assert Zt[3]!=AZ
    mP=cast(pq**4*newP[0]);mS=cast(pq**4*oldS[0]);mT=(mS-Zp[3]*mP)/Zt[3]
    assert mP!=AZ and mT!=AZ
    c0=[sum(row,AZ)for row in raw_base]
    d0=[qdot(row,c0)-v*v/2 for row,v in zip(raw_base,c0)]
    assert d0[is0]==AZ and d0[6]==-d0[8]!=AZ
    def raw_row(on,target):
        cc=[c0[i]for i in on];dd=[d0[i]for i in on]
        mat=[[AO]*len(on),cc,[v*v for v in cc],dd,[v**3 for v in cc],[v*z for v,z in zip(cc,dd)]]
        assert arank(mat)==6
        return vec(lin(mat,target)[1],on,n)
    L_t=raw_row([0,1,2,6,7,8],[t,t*t/2,t**3/3,AZ,t**4/4+mT,AZ])
    assert L_t[is0]!=AZ
    raw_base+=[L_t];c0.append(t);d0.append(AZ)
    L_r=raw_row(slots[:6],[r,r*r/2,r**3/3,AZ,r**4/4+Zp[2]*mP+Zt[2]*mT,AZ])
    raw_base+=[L_r];c0.append(r);d0.append(AZ)
    assert [sum(row,AZ)for row in raw_base]==c0
    assert all(not any(row[i:])for i,row in enumerate(raw_base))
    D=[[AZ]*7 for j in range(4)]
    for k,x in enumerate([AZ,p,t,r]):
        nn=nod(z for j,z in enumerate([AZ,p,t,r])if j!=k)
        nn=[f/E(nn,x)for f in nn]
        jj=[(0,AO)] if k==0 else ([(3,AO/2),(4,AO/2)] if k==1 else ([(5,AO)]if k==2 else [(6,AO)]))
        for j,v in jj:
            for m,a0 in enumerate(nn):D[m][j]+=a0*v
    U={():([AO]*len(c0),[AO])};Vs={}
    for j in range(1,5):
        for word in product('LY',repeat=j):
            v,f=U[word[1:]]
            U[word]=([qdot(row,v)for row in raw_base],J(f))if word[0]=='L' else ([x*z for x,z in zip(c0,v)],[AZ]+f)
            v,f=U[word]
            ov=[v[k]for k in slots]
            sig=plus(f,[qdot(row,ov)for row in D],-AO)
            if j<=3:
                assert not any(sig)
                assert v[is0]==E(f,s)
            else:Vs[word]=sig
    UW={word:([v[i]for i in slots],f)for word,(v,f)in U.items()}
    low=[v for word,(v,f)in UW.items()if len(word)<=3]
    c4=UW[tuple('YYYY')][0]
    assert arank(low)==6 and arank(low+[c4])==7
    mu=lin(low+[c4],[AZ]*len(low)+[AO])[1]
    er=lambda z:[E(v,z)for v in zip(*D)]
    ir=lambda z:[E(J(v),z)for v in zip(*D)]
    physical=[[v/2 for v in plus(raw_base[6],raw_base[8])],L_t,L_r,raw_base[7]]
    Theta=[plus(plus([row[j]for j in slots],er(s),row[is0]),ir(y[i]),-AO)for i,row in enumerate(physical)]
    k0=[qdot(plus(plus(th,Theta[0],-Zp[i]),Theta[1],-Zt[i]),c4)for i,th in enumerate(Theta)]
    for i,row in enumerate(Theta):
        assert row==plus(plus([Zp[i]*x for x in Theta[0]],Theta[1],Zt[i]),mu,k0[i])
        assert all(qdot(row,v)==AZ for word,(v,f)in UW.items()if len(word)<=2)
    assert all(qdot(Theta[j],UW[tuple('YYY')][0])==q for j,q in [(0,mP),(1,mT),(3,mS)])
    CtD=[c0[i]*d0[i]for i in slots]
    assert all(qdot(th,CtD)==AZ for th in Theta)
    z=[a+b*(mT/mP)for a,b in zip(Zp,Zt)]
    assert all(qdot(Theta[j],v)==z[j]*qdot(Theta[0],v)for j in range(4)for v in low)
    vv,aa=arank(list(Vs.values())),arank([f+[qdot(mu,UW[g][0])]for g,f in Vs.items()])
    assert (vv,aa)==(2,3)
    assert any(U[g][0][is0]-qdot(er(s),UW[g][0])!=AZ for g in Vs)
    print('separated p: actual s primitive pure c^3, actual pooled p and t pure live cubic, old rank six and distinct latent; fourth rank',vv,aa,flush=True)
    print('true nonzero raw second p←s and t←s, normalized first old x and raw p-pool g',xx,gm,flush=True)
    return n,raw_base,slots,is0,U,UW,Vs,D,mu,Theta,k0,Zp,Zt,z,w,y,livei,ep,er,ir

def assembly(order=None):
    n,G,slots,is0,U,UW,V,D,mu,Theta,k0,Zp,Zt,z,w,y,livei,ep,er,ir=ingress_split()
    late=[4,5,6,7] if order is None else list(order)
    pairs=[(i,j)for k,i in enumerate(late)for j in [3]+late[:k]]
    h=[[wi*E([cast(v)for v in f],1-yy)for wi,yy in zip(w,y)]for f in HH]
    M=[];rhs=[]
    rows={i:plus(plus(ir(y[i]),Theta[0],Zp[i]),Theta[1],Zt[i])for i in late}
    for word,f in V.items():
        v,f0=UW[word]
        ob={j:E(f0,y[j])-qdot(er(y[j]),v) for j in range(3,8)}
        if word[0]=='L':
            for j in ob:ob[j]+=z[j]*qdot(Theta[0],UW[word[1:]][0])
        assert ob[3]==U[word][0][is0]-qdot(er(y[3]),v)
        actual=[(qdot(G[6],U[word][0])+qdot(G[8],U[word][0]))/2,
                qdot(G[9],U[word][0]),qdot(G[10],U[word][0]),qdot(G[7],U[word][0])]
        act=actual+[qdot(rows[i],v)for i in range(4,8)]
        e=plus(act,[E(J(f0),yy)for yy in y],-AO)
        q=qdot(mu,v)
        for hh in h:
            M.append([hh[i]*ob[j]for i,j in pairs]+[hh[i]*q for i in late])
            rhs.append(-qdot(hh,e))
    rr=arank(M)
    ra=arank([l+[r]for l,r in zip(M,rhs)])
    print('true earliest split affine H system ranks',rr,ra,'variables',len(M[0]),flush=True)
    if rr!=ra:return rr,ra
    rr,g=lin(M,rhs)
    for k,i in enumerate(late):
        row=vec(plus(rows[i],mu,g[len(pairs)+k]),slots,n)
        for (j,l),c in zip(pairs,g):
            if j!=i:continue
            row=plus(row,vec(er(y[l]),slots,n),-c)
            row[is0 if l==3 else 11+late.index(l)]+=c
        G.append(row)
    G.extend([vec(ir(AO),slots,n),[AZ]*n])
    cmap=[16,11+late.index(livei.index(1)),11+late.index(livei.index(2))]
    ww=[AO]*3+[-AO]*3+[w[0]/2,w[3],w[0]/2,w[1],w[2]]+[w[i]for i in late]+[ep[-1],ep[0]]
    ys=[YY[i]for i in (0,1,2)*2]+[y[0],y[3],y[0],y[1],y[2]]+[y[i]for i in late]+[AO,AZ]
    assert len(ww)==len(ys)==len(G)==n
    for row in G[6:]:
        for i,j in enumerate(cmap):
            u=row[j]/ww[j];row[i]+=u;row[i+3]-=u
    assert [sum(row,AZ)for row in G]==ys
    assert all(not any(row[i:])for i,row in enumerate(G))
    assert all(not any(row[-2:])for row in G)
    assert all(row[j]/ww[j]==row[i+3]/ww[i+3]for row in G for i,j in enumerate(cmap))
    W={():([AO]*n,[AO])}
    pool=lambda v:[(v[6]+v[8])/2,v[9],v[10],v[7]]+[v[11+late.index(i)]for i in range(4,8)]
    for d in range(1,6):
        for word in product('LY',repeat=d):
            a,f=W[word[1:]]
            W[word]=([qdot(row,a)for row in G],J(f))if word[0]=='L' else ([aa*bb for aa,bb in zip(ys,a)],[AZ]+f)
            v,f=W[word]
            assert v[:3]==v[3:6]
            if d<=4:
                assert [v[i]for i in slots]==UW[word][0]
                assert v[7]==U[word][0][7]
            e=plus(pool(v),[E(f,yy)for yy in y],-AO)
            if d<=3:assert not any(e)
            if d==5 and word[0]=='L':assert all(qdot(hh,e)==AZ for hh in h)
    assert G[8][7]!=AZ and G[9][7]!=AZ
    x=[1-v for v in ys]
    raw=list(F);braw=[AZ]*8
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1));tail=[ww[j]*G[j][i]/ww[i] for j in js]
        head=[E(J(v),x[i])-qdot(tail,[E(v,x[j])for j in js])for v in zip(*DF)]
        raw.append(head+tail);braw.append(ww[i])
    ix=lambda i:8+n-1-i
    alias={ix(3+i):ix(j)for i,j in enumerate(cmap)}
    alias.update({ix(15):0,ix(16):7})
    A=[];b=[];iso={}
    for i,row in enumerate(raw):
        assert len(row)==i
        aa=[AZ]*len(A)
        for j,z0 in enumerate(row):aa[iso[j]]+=z0
        if i in alias:
            iso[i]=iso[alias[i]]
            assert aa==extend(A[iso[i]],len(aa)),i
            b[iso[i]]+=braw[i]
        else:
            assert all(extend(r,len(aa))!=aa for r in A)
            iso[i]=len(A);A.append(aa);b.append(braw[i])
    assert len(A)==20 and iso[ix(8)]<iso[ix(7)]<iso[ix(6)]
    print('actual literal 25→20 merges, true separated p positions in primal',tuple(iso[ix(i)]for i in (8,7,6)),flush=True)
    return A,b

if __name__=="__main__":
    if "--ingress-only" in sys.argv: ingress_split()
    else:
        out=assembly()
        if isinstance(out[0],int): print(out)
        else: replay(*out)
