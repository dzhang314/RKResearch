"""Physical reconstruction on the exact root. No numerical fitting."""
from exact import *
TAPS=[(i,j)for i in range(2,7)for j in range(1,i)]
PIV=[0,1,2,3,4,6,7,8,9,10,11,17,12,16,19]
BASE=[*range(12),12,13,16,17]
NEW=[14,15,18,19]
def row0(n):return [Z]*n
def ref(i,n):return [arb(j==i)for j in range(n)]
def matvec(M,x):return [dot(row,x)for row in M]
def mulmat(A,B):return [matvec(list(zip(*B)),u)for u in A]
def init(n):return [row0(n)for _ in range(n)]
def addmat(A,B,x):return [[v+x*w for v,w in zip(a,b,strict=True)]for a,b in zip(A,B,strict=True)]
def choose(data,verbose=True):
    aa,y,w0,w,H,qp,dvec,Ctar,A,aa_r=data
    r,p=y[-1],y[0]
    B=lambda t,k:t**(k+1)*(t-r)
    FF=[ [B(t,k)for t in y]for k in (0,1,3)]
    PP=[ [I(t,r,k)for t in y]for k in (0,1,3)]
    top=[ [h*(2*t-1)**k for h,t in zip(H,y)]for k in range(5)]
    qm=[q(t,p,r)/qp for t in y]
    G=init(7)
    for i in range(1,7):G[i][0]=IQ(y[i],p,r)/qp
    scat=[]
    for i,j in TAPS:
        S=init(7);S[i][0]=-qm[j];S[i][j]=O
        scat.append(S)
    W=[ [v+a*t for v,t in zip(d,y)]for d,a in zip(dvec,aa_r)]
    low=lambda S:[dot(h,matvec(S,f))for h in top for f in FF[:2]]+[
        dot(top[k],matvec(S,FF[2]))for k in (0,2)]
    pair=lambda S:[dot(h,matvec(S,f))for h in top[:4]for f in W]
    def output(S):return low(S)+pair(S)
    rhs=[dot(h,f)for h in top for f in PP[:2]]+[
        dot(top[k],PP[2])for k in (0,2)]
    YY=[t*t/2 for t in y]
    rhs.extend(a*dot(h,YY)for h in top[:4]for a in aa_r)
    offset=output(G)
    rhs=[t-v for t,v in zip(rhs,offset,strict=True)]
    M=list(map(list,zip(*map(output,scat))))
    J=[M[i]for i in PIV]
    v=solve(J,[rhs[i]for i in PIV])
    err=[dot(row,v)-s for row,s in zip(M,rhs,strict=True)]
    assert all(err[i].contains(0)for i in BASE+[19])
    assert all(abs(err[i])>rat('1/10000000')for i in NEW[:-1]),[err[i]for i in NEW]
    for a,S in zip(v,scat,strict=True):G=addmat(G,S,a)
    C=[matvec(list(zip(*G)),top[k])for k in (0,2)]
    assert all((x-z).contains(0)for a,b in zip(C,Ctar)for x,z in zip(a,b))
    h_eta=[dot(HH,[v-x for v,x in zip(matvec(G,y),YY)])/r for HH in [top[0],top[2]]]
    assert abs(h_eta[0])>rat('1/1000')
    mb=2*p*y[1]-3*p*r-4*y[1]*r+5*r*r
    assert rat('-.022369')<mb<rat('-.022368')
    # The three separated residuals are genuine size-12 extensions of
    # the size-seven source space, not repetitions of the four U6 reads.
    if verbose:
        print('15 selected rows have nonzero elimination pivots; all 16 base checks + one new read earned.')
        print('The other three new U4 read intervals:',*[err[i].str(12)for i in NEW[:-1]])
        print('eta_h0, eta_h1:',*[e.str(12)for e in h_eta],'; eta=0 alternative Mobius numerator',mb.str(12))
    return G
def front():
    F=[list(map(rat,r.split()))for r in ('','1/3','0 2/3','1/12 1/3 -1/12','7/4 -9 9/4 6',
      '-3/64 9/8 -9/64 -27/64 -1/64','-65/4 81 9/4 -33 -1 -32')]
    b=list(map(rat,'11/120 0 27/40 27/40 1/12 -8/15 1/120'.split()))
    c=[sum(row,Z)for row in F];F.append(b)
    D=[ref(0,8),ref(7,8),b+[Z],[v*x for v,x in zip(b,c)]+[Z]]
    core=lambda n:[ref(0,n),[O]*n,[O/(i+1)for i in range(n)],[O/(i+2)for i in range(n)]]
    D3=mulmat(inverse(core(4)),D)
    F.append([at(prim(w),P)for w in zip(*D3)])
    D4=mulmat(inverse(core(5)+[[P**j for j in range(5)]]),[q+[Z]for q in D]+[ref(8,9)])
    assert all((x-y).contains(0)for x,y in zip(F[-1]+[Z],[at(prim(w),P)for w in zip(*D4)]))
    return F,D4
def old(y):
    _,a,b,*_=y;r=y[-1]
    g=r*r*(3*b-2*r)/(6*a*(b-a))
    h=r*r*(2*r-3*a)/(6*b*(b-a))
    assert nz(g)and nz(h)
    e2=-a*a/2;e3=-g*e2/h
    v=(e3+b*b/2)/a
    R=[[],[a],[b-v,v],[r-g-h,g,h]]
    c=[Z,a,b,r]
    D=inverse([[O,x,x*x,e]for x,e in zip(c,[Z,e2,e3,Z])])[:3]
    assert (g*a+h*b-r*r/2).contains(0)
    assert (g*a*a+h*b*b-r**3/3).contains(0)
    assert (g*e2+h*e3).contains(0)
    return R,D,c
def physical(data,G,verbose=True):
    _,y,w0,w,*_=data
    R,DR,oldy=old(y)
    rc=oldy+oldy+y+[Z]
    rw=[O]*4+[-O]*4+w+[w0]
    RR=[row+row0(16-len(row))for row in R+R]
    DD=list(zip(*DR))
    match={j:8+y.index(t)for j,t in enumerate(oldy)if j};match[0]=15
    for i,u in enumerate(y+[Z]):
        row=[at(prim(p),u)for p in DD]+row0(12)
        if i<7:
            for j in range(i):
                z=G[i][j]
                row[8+j]+=z
                for k in range(4):row[k]-=z*at(DD[k],y[j])
                for k,v in match.items():
                    if v==8+j:
                        row[k]+=z/w[j]
                        row[k+4]-=z/w[j]
        RR.append(row)
    for ii,row in enumerate(RR):
        assert all(x.contains(0)for x in row[ii:])
        assert (sum(row,Z)-rc[ii]).contains(0)
        for k,j in match.items():assert (row[k+4]/rw[k+4]-row[j]/rw[j]).contains(0)
    F,D=front();D=list(zip(*D))
    raw=F[:];aout=row0(9);clocks=[O-u for u in rc]
    for j in range(15,-1,-1):
        ii=list(range(15,j,-1))
        rr=[rw[k]*RR[k][j]/rw[j]for k in ii]
        pr=[at(prim(p),clocks[j])-dot(rr,[at(p,clocks[k])for k in ii])for p in D]
        raw.append(pr+rr);aout.append(rw[j])
    fold={9:7}
    for j,m in match.items():fold[9+15-(j+4)]=9+15-m
    mat=[];out=[];which=[]
    for i,row in enumerate(raw):
        v=row0(len(mat))
        for j,x in enumerate(row):v[which[j]]+=x
        if i in fold:
            k=which[fold[i]]
            assert all((x-y).contains(0)for x,y in zip(v,mat[k]+row0(len(v)-len(mat[k])),strict=True))
            out[k]+=aout[i]
        else:
            assert all(any(nz(x-y)for x,y in zip(v,r+row0(len(v)-len(r)),strict=True))for r in mat)
            k=len(mat);mat.append(v);out.append(aout[i])
        which.append(k)
    assert len(mat)==20 and list(map(len,mat))==list(range(20))
    if verbose:print('All 20 surviving strict physical rows separated; exactly five prescribed fusions:',fold)
    return mat,out
if __name__=='__main__':
    _,data=check()
    G=choose(data)
    physical(data,G)
