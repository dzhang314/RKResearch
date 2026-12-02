"""True common-factor V and 25→20 signed folds, verified on original words."""
from point_two_old_low import *
from point_two_old_forward import forward

def physical():
    exact=literal_mesh()
    assert exact
    a,Q0=Q(A0),Q(u)
    b,c,k=map(Q,exact['W']);eq(k-o)
    ds=c*c-4*b; assert ds>Q('.19')
    w=[(-c-ds.sqrt())/2,(-c+ds.sqrt())/2]
    assert Q('.462')<w[0]<Q('.464') and Q('.910')<w[1]<Q('.912')
    T=[Q(s*A0),Q(A0*exact['t']),z,Q(A0*exact['x']),Q(exact['l']),Q(exact['m'])]+w+[a*Q0,a,o]
    assert all(z<x<o for i,x in enumerate(T)if i not in (2,10))
    assert min(abs(x-y)for x,y in combinations(T,2))>Q('.029')
    g=[integ(nodal(T[:i]+T[i+1:],Q),Q)for i in range(11)]
    for x in g:G(x)
    mass=[t/ev(nodal(T[:i]+T[i+1:],Q),y,z)for i,(t,y) in enumerate(zip(g,T))]
    assert all(abs(x)>Q('.008')for x in mass)
    for j in range(12):eq(dot(mass,[t**j for t in T],z)-o/(j+1))
    xi=Q(exact['xi'])
    assert min(abs(a*xi-v)for v in T)>Q('.004')
    print('Actual scalar degree-eleven rule (all 12 moments), two distinct interior quadratic roots, gaps >.029; live off-mesh quartic factor')
    Y=[v/a for v in T]
    gamma=[t/g[0]for t in g[:-1]]
    for i,r in zip((1,3,2),exact['q']):eq(gamma[i]-Q(r))
    eq(g[0]-Q(exact['gs']))
    C=[o]+Y[:-1]
    f=[-Q0/4]+[z]*10
    pre=[[v**j for v in C]for j in range(1,4)]+[f]
    H,GP=[list(map(Q,exact[p]))for p in ('H','G')]
    G(H[0]);eq(ev(H,xi,z));eq(ev(GP,xi,z))
    L=[[Y[0]**2/2],[Q(exact['pp']),Q(exact['rr'])]]
    assert all(len(p)==i+1 for i,p in enumerate(L))
    for i in (2,3):
        y=Y[i]
        C3=[row[:3]for row in pre]
        rhs=[y*y/2,y**3/3,y**4/4+ev(GP,y,z)/gamma[i],ev(H,y,z)/gamma[i]]
        q=solve([C3[j]for j in (0,1,3)],[rhs[j]for j in (0,1,3)],Q,G)
        eq(dot(C3[2],q,z)-rhs[2])
        if i==3:q+=[Q(1,7)]
        L.append(q)
    ii=(0,1,2,4) # actual old1, s, t, x; the origin column is separate.
    for i in range(4,10):
        y=Y[i];rhs=[y*y/2,y**3/3,y**4/4+ev(GP,y,z)/gamma[i],ev(H,y,z)/gamma[i]]
        row=solve([[p[j]for j in ii]for p in pre],rhs,Q,G)
        L.append(row[:3]+[z]+row[3:])
    assert len(L)==10
    raw=[[],[Q0],[o-o/(2*Q0),o/(2*Q0)],[z,z,z],[Q0,z,z,z],
         [o-o/(2*Q0),o/(2*Q0),z,z,z]]
    for i,rr in enumerate(L):
        raw.append([Y[i]-sum(rr,z),z,rr[0],z,z,z]+rr[1:]+[z]*(i+1-len(rr)))
    raw.append([o/a]+[z]*15)
    yy=[z,Q0,o,z,Q0,o]+Y
    wb=[o,o,o,-o,-o,-o]+mass
    plain=[v[:]for v in raw]
    pairs={3:8,4:14,5:15}
    for n,k in pairs.items():
        for j in range(k+1,17):
            shift=wb[n]*raw[j][k]/wb[k]
            raw[j][n]+=shift;raw[j][n-3]-=shift
            eq(raw[j][n]/wb[n]-raw[j][k]/wb[k])
    for i,(row,c0)in enumerate(zip(raw,yy)):
        assert len(row)==i
        eq(sum(row,z)-c0)
    def word(k,V,W,P):
        if k:
            for p,q in zip(V,W):eq(p-q)
            for i in range(3):eq(W[i]-W[i+3])
            b=[gamma[i]*(v-ev(P,y,z))for i,(v,y) in enumerate(zip(W[6:-1],Y))]
            if k<=3:
                for h0 in b:eq(h0)
            else:
                C1=linterp(Y[:3],b[:3],Q,G)
                for y,h0 in zip(Y,b):eq(ev(C1,y,z)-h0)
                eq(ev(C1,xi,z))
        if k==4:return 1
        return 1+word(k+1,[v*y for v,y in zip(V,yy)],[v*y for v,y in zip(W,yy)],[z]+P)+word(
            k+1,[dot(p,V,z)for p in plain],[dot(p,W,z)for p in raw],[z]+[v/(j+1)for j,v in enumerate(P)])
    assert word(0,[o]*17,[o]*17,[o])==31
    print('All 31 original reverse words through four, before/after actual gauge; scalar cubic exact and true quartic (Y−ξ)P1')
    assert abs(raw[9][8])>Q('.14')
    Fw,DF=forward()
    Fw=[[Q(t)for t in r]for r in Fw]
    DF=[[Q(t)for t in r]for r in DF]
    A=[p[:]for p in Fw];bb=[z]*8;c=[sum(r,z)for r in Fw]
    X=[o-a*v for v in yy]; idx=lambda i:24-i
    fold={idx(16):0,idx(15):7,idx(3):idx(8),idx(4):idx(14),idx(5):idx(15)}
    slot=dict(enumerate(range(8)))
    for i in range(16,-1,-1):
        k=idx(i);J=list(range(16,i,-1))
        ts=[a*wb[j]*raw[j][i]/wb[i]for j in J]
        F1=[dot(p,[X[i]**(h+1)/(h+1)for h in range(5)],z)-dot(ts,[ev(p,X[t],z)for t in J],z)
            for p in zip(*DF)]+ts
        assert len(F1)==k
        vv=[z]*len(A)
        for j,w0 in enumerate(F1):vv[slot[j]]+=w0
        if k in fold:
            n=slot[k]=slot[fold[k]]
            eq(X[i]-c[n])
            for u0,v in zip(vv,A[n]+[z]*(len(A)-n)):eq(u0-v)
            bb[n]+=wb[i]
        else:
            slot[k]=len(A);A.append(vv);bb.append(wb[i]);c.append(X[i])
    assert list(map(len,A))==list(range(20))
    for i,j in combinations(range(20),2):
        assert any(0 not in t-r for t,r in zip(A[i]+[z]*(20-i),A[j]+[z]*(20-j)))
    for r,x in zip(A,c):eq(sum(r,z)-x)
    j,k=slot[idx(8)],slot[idx(9)];assert 7<k<j
    G(A[j][k]);G(bb[j]);eq(c[j]-o)
    assert slot[idx(15)]==slot[idx(5)]==7
    print('True 25→20; literal 2/3 forward/last-active/negative-old triple, separate active zero stage, all five full-row folds')
    return A,bb
if __name__=='__main__':physical()
