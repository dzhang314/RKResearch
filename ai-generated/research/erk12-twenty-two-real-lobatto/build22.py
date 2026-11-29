"""Exact real 22-stage order-twelve Lobatto splice, standard-library only."""
import argparse,json
from pathlib import Path
from functools import cache
from math import prod
from radical import K,G,H,J,integerize
Z,O=K(0),K(1)
def dt(a,b):return sum((u*v for u,v in zip(a,b)),Z)
def zer(n):return [Z]*n
def e(i,n):return [K(j==i)for j in range(n)]
def pad(r,n):return r+zer(n-len(r))
def plus(f,g):n=max(len(f),len(g));return [a+b for a,b in zip(pad(f,n),pad(g,n))]
def scale(X,a):return [x*a for x in X]
def minus(f,g):return plus(f,scale(g,-1))
def ev(p,x):
    z=Z
    for a in reversed(p):z=a+x*z
    return z
def intp(p):return [Z]+[x/K(j+1)for j,x in enumerate(p)]
def integral(p):return sum((x/K(j+1)for j,x in enumerate(p)),Z)
def mul(f,g):
    z=zer(len(f)+len(g)-1)
    for i,a in enumerate(f):
        if a:
            for j,b in enumerate(g):
                if b:z[i+j]=z[i+j]+a*b
    return z
def nodal(xs):return prodpol([[-x,O]for x in xs])
def prodpol(ps):
    p=[O]
    for f in ps:p=mul(p,f)
    return p
def reflect(p):
    z=[Z]
    for a in reversed(p):z=plus([a],mul([O,-O],z))
    while len(z)>1 and not z[-1]:z.pop()
    return z
def transpose(M):return list(map(list,zip(*M)))
def mat(A,B):return [[dt(a,b)for b in transpose(B)]for a in A]
def elim(M,limit):
    W=[list(map(K,r))for r in M];piv=[];r=0
    for j in range(limit):
        k=next((k for k in range(r,len(W)) if W[k][j]),None)
        if k is None:continue
        W[r],W[k]=W[k],W[r]
        W[r]=scale(W[r],1/W[r][j])
        for i in range(len(W)):
            if i!=r and W[i][j]:W[i]=minus(W[i],scale(W[r],W[i][j]))
        piv.append(j);r+=1
    return W,piv
def solve(A,B):
    W,I=elim([a+b for a,b in zip(A,B,strict=True)],len(A))
    assert I==list(range(len(A))),('singular solve',len(A),I)
    return [r[len(A):]for r in W]
def span(rows):
    W,ii=elim(rows,len(rows[0]));return W[:len(ii)]
def in_span(xs,rows):
    W,ii=elim(rows,len(xs))
    for r,j in zip(W,ii):xs=minus(xs,scale(r,xs[j]))
    return not any(xs)
def point(u,n):return [u**j for j in range(n)]
def power_mom(n):return [K(1,j+1)for j in range(n)]
def rowAt(D,u):return mat([point(u,len(D))],D)[0]
def intAt(D,u):return mat([[u**(j+1)/K(j+1)for j in range(len(D))]],D)[0]
def fchart():
    A=[list(map(K,r))for r in [
      [],['1/3'],[0,'2/3'],['1/12','1/3','-1/12'],['7/4',-9,'9/4',6],
      ['-3/64','9/8','-9/64','-27/64','-1/64'],['-65/4',81,'9/4',-33,-1,-32]]]
    b=list(map(K,['11/120',0,'27/40','27/40','1/12','-8/15','1/120']))
    c=[sum(r,Z)for r in A];mu=b+[Z];mu1=[x*y for x,y in zip(b,c)]+[Z]
    A.append(b)
    D4=solve([point(Z,4),point(O,4),power_mom(4),[K(1,j+2)for j in range(4)]],[e(0,8),e(7,8),mu,mu1])
    A.append(intAt(D4,K(1,2)))
    D5=solve([point(Z,5),point(O,5),power_mom(5),[K(1,j+2)for j in range(5)],point(K(1,2),5)],
             [e(0,9),e(7,9),pad(mu,9),pad(mu1,9),e(8,9)])
    return A,D5,mu
def reverse(a,r):
    x=2*r*r*(2*r-1)/3;y=-r*r*(2*r-1)*(6*r-7)/6;k=r*r*(r-1)*(2*r-1);j=r*r*(1-r)/a
    A=[[],[a],[O/2-O/(8*a),O/(8*a)],[-O+O/(2*a),-O/(2*a),2*O],[O/6,Z,2*O/3,O/6],[r-j-x-y-k,j,x,y,k]]
    k3=16*r*r*(1-r)**2;k4=2*r*r*(r-1)*(2*r-1)
    F=[point(Z,4),point(O,4),power_mom(4),[r**j-k3*K(1,2)**j-k4 for j in range(4)]]
    d=[e(0,6),e(4,6),[O/6,Z,2*O/3,O/6,Z,Z],[Z,Z,-k3,-k4,Z,O]]
    return A,solve(F,d)
def orbit(A,D,n):
    c=[sum(r,Z)for r in A];level=[([O]*len(A),[O])];q=[]
    for j in range(1,n+1):
        level=[e for d,p in level for e in [([dt(r,d)for r in A],intp(p)),([a*b for a,b in zip(c,d)],[Z]+p)]]
        if j<n:
            assert all(minus(p,[dt(r,d)for r in D])==zer(len(D))for d,p in level)
        else:q=[minus(p,[dt(r,d)for r in D])for d,p in level]
    return span(q)
@cache
def forest(n,lo=1):
    if not n:return [()]
    return [(t,)+r for i in range(lo,n+1)for t in trees(i)for r in forest(n-i,i) if not r or i!=size(r[0]) or t<=r[0]]
@cache
def trees(n):return tuple(forest(n-1))
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fac(t):return size(t)*prod(map(fac,t))
def phi(A):
    @cache
    def compute(t):
        ch=[act(u)for u in t];return [prod((u[i]for u in ch),start=O) for i in range(len(A))]
    @cache
    def act(t):return [dt(r,compute(t))for r in A]
    return compute
def resid(A,D,n):
    f=phi(A)
    for i in range(1,n):
        for t in trees(i):
            assert minus([Z]*(i-1)+[K(i,fac(t))],[dt(r,f(t))for r in D])==zer(len(D))
    return span([minus([Z]*(n-1)+[K(n,fac(t))],[dt(r,f(t))for r in D])for t in trees(n)])
def merge(A,b):
    out=[];wt=[];who=[];aliases=[];inv={}
    for i,row in enumerate(A):
        assert len(row)<=i
        v=zer(len(out))
        for j,a in enumerate(row):
            if a:v[who[j]]=v[who[j]]+a
        key=tuple((j,z)for j,z in enumerate(v) if z)
        if key in inv:
            h,k=inv[key];aliases.append((i,h));wt[k]=wt[k]+b[i]
        else:k=len(out);inv[key]=(i,k);out.append(v);wt.append(b[i])
        who.append(k)
    return out,wt,aliases
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--emit',type=Path);ap.add_argument('--integer',type=Path);ap.add_argument('--alias',type=int,default=2);ap.add_argument('--early',type=int,default=1);ap.add_argument('--next',type=int,default=4);ap.add_argument('--rough',type=int,default=3);ap.add_argument('--mix',type=int,default=1);a=ap.parse_args()
    xs=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
    ys=[O-x for x in xs];ss=range(7);es,fs=a.early,a.next
    assert len({0,3,6,a.alias,es,fs})==6
    assert len(set(xs))==7
    Qs=[integral(scale(nodal([y for y in xs if y!=x]),1/ev(nodal([y for y in xs if y!=x]),x)))for x in xs]
    assert all(Qs) and all(sum((w*x**j for w,x in zip(Qs,xs)),Z)==K(1,j+1) for j in range(12))
    R,DR=reverse(ys[a.rough],ys[a.mix]);W=orbit(R,DR,4);assert len(W)==2
    s0,s1=[ev(p,ys[es])for p in W]
    w=minus(scale(W[0],s1),scale(W[1],s0))
    assert ev(w,ys[es])==0 and ev(w,ys[fs])
    root=[xs[i]for i in ss if i not in (es,fs)]
    B=mul(nodal(root),reflect(intp(w)))
    later=integral([Z]+B)/integral(B)
    assert later not in xs
    print('Exact independent chronological pairing, new forward clock',later.strs(),flush=True)
    F,D5,mu=fchart();a0=xs[a.alias]
    F+=[intAt(D5,a0),intAt(D5,later)]
    DF=solve([point(Z,6),point(O,6),power_mom(6),point(xs[3],6),point(a0,6),point(later,6)],
      [e(0,11),e(7,11),pad(mu,11),e(8,11),e(9,11),e(10,11)])
    U=resid(F,DF,7);assert len(U)==4
    assert all(not ev(p,Z) and not ev(p,O)for p in U)
    root_poly=nodal(root+[later]);assert in_span(root_poly,U)
    live=[i for i in ss if i not in (0,6,es)]
    c2=solve([[Qs[i]*ev(p,xs[i])for i in live]for p in U],
          [[integral(mul(p,reflect(intp(q))))for q in W]for p in U])
    vre=[[ev(q,ys[i])for q in W]for i in [es,fs]]
    corr={i:s for i,s in zip(live,mat(c2,solve(vre,[e(0,2),e(1,2)])))}
    assert corr[fs][1]==0
    graft=[es,fs]+[i for i in ss if i not in (es,fs)]
    site0=[ys.index(sum(r,Z))for r in R];B=[O]*6+[-O]*6+[Qs[i]for i in graft]
    L=R+[pad(r,6+i)for i,r in enumerate(R)]
    def meas(i):
        vec=pad(scale(rowAt(DR,ys[i]),-1),19)
        vec[12+graft.index(i)]=O
        for j,h in enumerate(site0):
            if h==i:vec[j]+=1/Qs[i];vec[6+j]-=1/Qs[i]
        return vec
    num={}
    for i in graft:
        q=pad(intAt(DR,ys[i]),19)
        if i in corr:
            for j,z in zip([es,fs],corr[i]):
                if z:
                    assert j in num
                    q=plus(q,scale(meas(j),z))
        assert not any(q[len(L):]);num[i]=len(L);L.append(q[:len(L)])
    assert all(sum(l,Z)==y for l,y in zip(L,[ys[i]for i in site0]*2+[ys[i]for i in graft]))
    for j,i in enumerate(site0):
        v=6+j;h=num[i]
        for l in L:
            assert pad(l,19)[v]/B[v] == pad(l,19)[h]/B[h]
    A=F[:];b=zer(len(A));cl=[]
    for j in range(18,-1,-1):
        ci=O-sum(L[j],Z);l=[B[i]*L[i][j]/B[j]for i in range(18,j,-1)]
        a0=intAt(DF,ci)
        for t,x in zip(l,cl):
            if t:a0=minus(a0,scale(rowAt(DF,x),t))
        A.append(a0+l);b.append(B[j]);cl.append(ci)
    cols,wts,merges=merge(A,b)
    assert len(cols)==22 and len(merges)==8,merges
    assert all(sum(wts[i]*sum(cols[i],Z)**j for i in range(22))==K(1,j+1)for j in range(12))
    nb=13*sum((z*sum(row,Z)**12 for z,row in zip(wts,cols)),Z)-1
    assert nb and not any(nb.v[1:])
    print('Exact 6-grade forward and 4-word reverse identities, scaling, chronology, original 30→22 literal fold and scalar order checked.')
    print('Literal raw aliases (zero-based):',merges)
    print('Order-13 normalized bush defect:',nb.v[0])
    if a.emit:
        data={'A':[[x.strs()for x in l]for l in cols], 'b':[x.strs()for x in wts],'c':[sum(l,Z).strs()for l in cols]}
        a.emit.write_text(json.dumps(data,separators=(',',':'))+'\n')
    if a.integer:
        d,As=integerize([c for row in cols for c in row]);e0,bs=integerize(wts)
        print('Integer denominator lengths:',len(str(d)),len(str(e0)))
        with a.integer.open('w')as f:
            print(22,d,e0,file=f)
            for v in As+bs:print(*v,file=f)
if __name__=='__main__':main()
