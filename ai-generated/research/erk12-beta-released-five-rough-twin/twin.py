"""First literal repeated-clock row, with a true grade-eight difference."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-released-five-fourth-hole'))
from hole import *
import argparse,gzip,hashlib,json
D0,D1,D2,U=list(map(Q,['1/10','1/3','2/5','3/5']))
T=list(map(Q,['2/3','4/5','17/20','19/20']))

def build(clocks=None,late=False):
    raw=exact();old,_,_,_,_,B,m,_,_,_=raw
    A=[list(a)for a in old[:9]]
    c=[sum(a,F(0))for a in A]
    x,y=c[7:9];e=F(str(E))
    H=lambda q:q*pe(J,q)
    M=list(shape(A,T5).values());G=shape(A,T5)
    eta=[(eq(A[7],G[t][:7])-x**size(t)/size(t))/H(x)for t in T5]
    U0=[rect(M,[F(Q(1,j)if size(t)==j else 0)for t in T5],9,F,True)for j in range(1,6)]
    U0.append(rect(M,eta,9,F,True))
    pad=lambda w,j:list(w)+[F(0)]*(j-len(w))
    def poly(q):
        return [sum(w*q**(j+1)for j,w in enumerate(v[:5]))+v[5]*H(q)for v in zip(*U0,strict=True)]
    assert poly(x)==pad(A[7],9)and poly(y)==pad(A[8],9)
    us=[F(0),x,y]
    modes=[]
    d0,d1,d2,u,*tail=list(map(lambda q:F(str(q)),[D0,D1,D2,U,*T]))if clocks is None else clocks
    def ordrow(q):
        rr=pad(poly(q),len(A))
        for tap,roots,pow0 in modes:
            v=prod(q-k for k in roots)*pow0(q)
            rr=[a+v*b for a,b in zip(rr,pad(tap,len(rr)),strict=True)]
        A.append(rr);c.append(q);us.append(q)
    def source(j,G,K):
        w=rect([r[:K]for r in G],[-r[j]for r in G],K,F,True)+[F(0)]*(j-K)+[F(1)]
        assert all(not eq(w,r[:j+1])for r in G)
        return w
    def v5(j,slope):
        ww=source(j,list(shape(A,T5).values()),9)
        modes.append((ww,list(us),lambda q:F(1)+slope*q))
    ordrow(d0);v5(9,1)
    ordrow(d1);v5(10,1)
    A.append(pad(B,11));c.append(e);v5(11,-1)
    assert rank(list(shape(A,T6).values()))==12
    ordrow(d2)
    boot=source(12,list(shape(A,T6).values()),12)
    modes.append((boot,list(us),lambda q:F(1)+q))
    ordrow(u)
    T7=catalog(7);R7=shape(A,T7)
    assert rank(list(R7.values()))==14
    oldD=source(13,[f for t,f in R7.items()if size(t)<=6],12)
    modes.append((oldD,list(us),lambda q:F(1)))
    # The adjacent twin reads the first copy directly. The delayed twin
    # instead reads the first distinct ordinary tail donor, at grade eight.
    if late:
        ordrow(tail[0]);tail=tail[1:]
        R7=shape(A,catalog(7));assert rank(list(R7.values()))==14
        R8=shape(A,catalog(8));assert rank(list(R8.values()))==15
        tap=source(14,list(R7.values()),14)
        witness=next(t for t,w in R8.items()if eq(tap,w))
    else:
        tap=oldD
        witness=next(t for t,w in R7.items()if eq(tap,w))
    grade=8 if late else 7
    assert size(witness)==grade
    j=len(A)
    A.append([a+b for a,b in zip(pad(A[13],j),tap,strict=True)]);c.append(u)
    assert A[j][j-1]==1 and [sum(a,F(0))for a in A]==c
    ct=[F(-1)if k==13 else F(1)if k==j else F(0)for k in range(j+1)]
    VV=shape(A,catalog(grade+1));w=(witness,)
    assert all(not eq(ct,r)for t,r in VV.items()if size(t)<=grade)
    assert eq(ct,VV[w])==grade*eq(tap,VV[witness][:j]) and eq(ct,VV[w])
    modes.append((ct,list(us),lambda q:(1+q)/4))
    # Actually transmit the rough twin contrast to all subsequent receivers.
    for q in tail:ordrow(q)
    assert len(A)==19 and [sum(a,F(0))for a in A]==c
    assert all(A[i][j]for i in range(j+1,19))
    ix=[0]+[k for k in range(7,19)if k not in (11,j)]
    assert [c[i]for i in ix]==us and len(set(map(str,us)))==11
    nu=[1/prod(c[i]-c[k]for k in ix if i!=k)if i in ix else F(0)for i in range(19)]
    return A,c,nu,tap,ct,m,witness

def full(r):
    A,c,nu,d,v,m,w=r
    j=len(v)-1;grade=size(w);late=j==15
    T=catalog(10);Z=shape(A,T)
    assert len(Z)==1205 and all(not eq(nu,f)for f in Z.values())
    orders=[rank([f for t,f in Z.items()if size(t)<=k])for k in (7,8,9,10)]
    assert orders==([14,15,17,18]if late else [14,16,17,18]),orders
    assert not eq(nu,[1]*19)and nu[13] and not nu[j]
    t=(w,);z=Z[t]
    assert z[13]!=z[j] and z[j]-z[13]==grade*eq(d,Z[w][:j])
    r1=(t,)
    def freeze_copy(row,i):
        if i<=j:return row
        out=list(row);out[13]+=out[j];out[j]=F(0)
        return out
    Z2=shape([freeze_copy(row,i)for i,row in enumerate(A)],[x for x in T if size(x)<=grade+2])
    assert all(Z[r1][i]!=Z2[r1][i]for i in range(j+1,19))
    log('True physical repeated clock; first difference at stage-profile size',grade+1,
        '; first later twin-contrast transmission at size',grade+2)
    log('Complete actual prefix ranks V7-10:',orders,'; sole V10 row annihilates all 1205 original rooted shapes.')
    return r

def encode(r):
    A,c,nu,d,v,m,w=r
    f=lambda z:[str(F(z).a[i])for i in range(12)]
    ff=lambda a:[f(v)for v in a]
    out=dict(A=[ff(row)for row in A],c=ff(c),nu=ff(nu),d=ff(d),v=ff(v),m=list(map(str,co(m))),w=w)
    return (json.dumps(out,separators=(',',':'),sort_keys=True)+'\n').encode()

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--emit',type=Path);p.add_argument('--late',action='store_true');a=p.parse_args()
    w=encode(full(build(late=a.late)))
    print('Literal SHA-256',hashlib.sha256(w).hexdigest(),len(w),flush=True)
    if a.emit:a.emit.write_bytes(gzip.compress(w,mtime=0))
    else:assert w==gzip.decompress(Path(__file__).with_name('literal-late.json.gz'if a.late else 'literal.json.gz').read_bytes())
