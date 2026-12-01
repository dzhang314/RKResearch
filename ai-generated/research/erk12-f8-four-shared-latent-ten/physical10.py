"""Literal real 20-stage order-ten comparison with a new grade-five input."""
from ingress import *

def assembly():
    L,D,U,V,mu,mp,mt,kr,zp,zt,w,y,livei=ingress()
    lp=len(y);n=17;slots=[0,1,2,6,7,8,9]
    late=list(range(3,lp))
    def eps(word):
        if word[0]=='Y':return [AZ]*lp
        u=U[word[1:]][0]
        return [a*qdot(mp,u)+b*qdot(mt,u)for a,b in zip(zp,zt)]
    k=[AZ,AZ,kr,cast(Q(1,7)),AZ,AZ,AZ,AZ]
    assert len(k)==lp
    G=[extend(row,n)for row in L[:3]*2]+[vec(L[j],slots[:j],n)for j in range(3,7)]
    for i in late:
        row=[E(J(v),y[i])for v in zip(*D)]
        row=plus(plus(plus(row,mp,zp[i]),mt,zt[i]),mu,k[i])
        row=vec(row,slots,n)
        G.append(row)
    G.extend([vec([E(J(v),AO)for v in zip(*D)],slots,n),[AZ]*n])
    ep=[E(J(nod(q for j,q in enumerate(YY)if i!=j)),AO)/E(nod(q for j,q in enumerate(YY)if i!=j),YY[i]) for i in (0,len(YY)-1)]
    sw=[w[0]/2,w[0]/2,*w[1:],ep[-1],ep[0]]
    # The three old signs are unrelated to the actual p mass.
    weights=[AO]*3+[-AO]*3+sw
    yraw=[YY[i]for i in [0,1,2]*2]+[y[0],*y,AO,AZ]
    assert len(yraw)==n and len(weights)==n
    cmap=[16,7+livei.index(1),7+livei.index(2)]
    for row in G[6:]:
        for i,j in enumerate(cmap):
            q=row[j]/weights[j];row[i]+=q;row[i+3]-=q
    assert [sum(row,AZ)for row in G]==yraw
    assert all(not any(row[i:])for i,row in enumerate(G))
    assert all(not any(row[-2:])for row in G)
    assert all(row[j]/weights[j]==row[i+3]/weights[i+3]for row in G for i,j in enumerate(cmap))
    ZW={():([AO]*n,[AO])}
    pool=lambda v:[(v[6]+v[7])/2]+v[8:15]
    for kk in range(1,6):
        for word in product('LY',repeat=kk):
            v,f=ZW[word[1:]]
            ZW[word]=([qdot(row,v)for row in G],J(f))if word[0]=='L' else ([a*b for a,b in zip(yraw,v)],[AZ]+f)
            v,f=ZW[word];err=plus(pool(v),[E(f,yy)for yy in y],-AO)
            assert v[:3]==v[3:6]
            if kk<=4:assert [v[i]for i in slots]==U[word][0]
            if kk<=3:assert not any(err)
            if kk==4:assert err==eps(word)
    orig=tuple('YYYY')
    assert qdot(mu,U[orig][0])==AO
    assert ZW[tuple('LY')][0][6]!=y[0]**2/2
    c4=U[orig][0]
    u3=late[0];col0=[E(J(v),y[u3])for v in zip(*D)]
    base=plus(plus(col0,mp,zp[u3]),mt,zt[u3])
    assert ZW[tuple('LYYYY')][0][7+u3]-qdot(base,c4)==cast(Q(1,7))
    print('actual first unshared receiver transmits its independent old quartic input by 1/7 (exact)',flush=True)
    raw=list(F);braw=[AZ]*8
    x=[1-u for u in yraw]
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1));tail=[weights[j]*G[j][i]/weights[i]for j in js]
        head=[E(J(v),x[i])-qdot(tail,[E(v,x[j])for j in js])for v in zip(*DF)]
        raw.append(head+tail);braw.append(weights[i])
    ix=lambda i:8+n-1-i
    aliases={ix(3+i):ix(j)for i,j in enumerate(cmap)}
    aliases.update({ix(15):0,ix(16):7})
    assert len(aliases)==5
    A=[];b=[];iso={}
    for i,row in enumerate(raw):
        assert len(row)==i
        u=[AZ]*len(A)
        for j,q in enumerate(row):u[iso[j]]+=q
        if i in aliases:
            iso[i]=iso[aliases[i]]
            assert u==extend(A[iso[i]],len(u)),i
            b[iso[i]]+=braw[i]
        else:
            assert all(extend(row,len(u))!=u for row in A),i
            iso[i]=len(A);A.append(u);b.append(braw[i])
    assert len(A)==20
    assert list(map(len,A))==list(range(20))
    assert A[iso[ix(6)]][iso[ix(7)]]!=AZ
    for j in slots[3:]:assert iso[ix(j)]>=8
    print('actual 25→20: three old negative row fusions and both literal endpoint fusions; all four shared raw scalars retained',flush=True)
    return A,b

def check10(A,b):
    @lru_cache(None)
    def Phi(u):
        return [prod(v)for v in zip(*(flow(t)for t in u),strict=True)] if u else [AO]*20
    @lru_cache(None)
    def flow(u):return [qdot(row,Phi(u))for row in A]
    T=[()];cnt=0
    for n in range(1,11):
        for t in T:assert qdot(b,Phi(t))*P['fac'](t)==AO,(n,name(t))
        cnt+=len(T);T=sorted({u for t in T for u in attach(t)})
    assert cnt==1205 and len(T)==1842
    for t in T:
        e=qdot(b,Phi(t))*P['fac'](t)-AO
        if e!=AZ:
            print('exact 1205 original through size-ten; first size11 failure',name(t),K.to_sympy(e).evalf(14),flush=True)
            break
    else:raise AssertionError('no degree-11 obstruction')

if __name__=='__main__':check10(*assembly())
