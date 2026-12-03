"""Independent integer scalar PRS and exact padded projection interpolation."""
from os import environ
environ["SYMPY_GROUND_TYPES"]="python"
import sympy as s
from sympy.polys.rings import ring
from sympy.polys.euclidtools import dup_prs_resultant
from math import factorial
from common import gates, intpair, FIXED, FIBRES, report

ROOTS=[["-41/4","2101/80","-921/80","16/5","-207/80","57/80"],["8047/357","-140612/1071","290702/1071","-301772/1071","17803/119","-3560/119"],["-7429/48","1111129/1920","-11441/30","-3129343/1920","1327221/320","-4499693/960","1453759/480","-2193083/1920","224227/960","-2563/128"],["15324117443638462878546550789/20741927160354790388697600","-7267425680359725475532580824971/933386722215965567491392000","12199904798876654467394041091359/350020020830987087809272000","-55089012519450072939194147312563/565688922555130646964480000","13540457535632055549266527070335169/56003203332957934049483520000","-3467666185447511677282851323736487/5600320333295793404948352000","1392875117976976431303122015741399/1037096358017739519434880000","-29487771356347441559969523162954077/14000800833239483512370880000","32050604536081236006069953103792103/14000800833239483512370880000","-5287798122113197267322971409540963/3111289074053218558304640000","23614818824501168445516077980116247/28001601666478967024741760000","-553266591779890249998107370699361/2074192716035479038869760000","20105308885117696126821785452313/414838543207095807773952000","-39792875652612246767498043721/10370963580177395194348800"],["65/3","-455/6","133/3","-43/6"],[],[],[],["-1"]]

def checked_fibres_by_places(abc,guards,root_rows=None):
    """Exact fibre degree bound from tame places + actual characteristic-zero roots."""
    x,w=s.symbols("x w")
    out=[]
    def trim(poly):
        while poly and not poly[-1]:poly.pop()
        return poly
    def normdeg(polys,p):
        v=[]
        for q in polys:
            q=trim(q[:])
            while q:
                n,m=len(v)-1,len(q)-1
                a=v[:]
                h=pow(q[-1],-1,p)
                for r in range(n-m,-1,-1):
                    c=a[m+r]*h%p
                    for j,u in enumerate(q):
                        a[r+j]=(a[r+j]-c*u)%p
                v,q=q,trim(a)
        return len(v)-1
    def eva(cs,a,p):
        v=0
        for c in reversed(cs):v=(a*v+c)%p
        return v
    for it,(cs,_,degree,killer) in enumerate(FIBRES):
        f=s.Poly.from_list(list(reversed(cs)),x,domain=s.QQ)
        assert f.is_irreducible
        K=s.QQ.alg_field_from_poly(f,alias="a")
        a=K.unit
        mx=max(int(i) for pp in [*abc,*guards] for i,_ in pp)
        powers=[K.one]
        for j in range(mx):powers.append(a*powers[-1])
        def cv(d):
            res={}
            for (i,j),n in d.items():
                nj=int(j)
                res[(nj,)]=res.get((nj,),K.zero)+int(n)*powers[int(i)]
            return s.Poly.from_dict(res,w,domain=K)
        pols=[cv(d) for d in abc]
        nonzero=[i for i,q in enumerate(pols) if not q.is_zero]
        assert nonzero
        counts=[0,0,0]
        if degree:
            rr=root_rows[it]
            assert rr and degree==1
            root=K.zero
            for c in reversed(rr):
                root=root*a+K.convert(s.Rational(c))
            def split(arr):
                # Dense descending coefficients; divide by the known forbidden root.
                if len(arr)<2:
                    return [],arr[-1]
                out=[arr[0]]
                for c in arr[1:-1]:out.append(c+root*out[-1])
                return out,arr[-1]+root*out[-1]
            _,value=split(cv(guards[killer]).rep.to_list() or [K.zero])
            assert value==K.zero
            for i in nonzero:
                src=pols[i].rep.to_list()
                while src:
                    q,r=split(src)
                    if r!=K.zero:break
                    counts[i]+=1
                    src=q
                assert counts[i]>0
        found=False
        for p in s.primerange(31,1490):
            p=int(p)
            if cs[-1]%p==0:continue
            if degree:
                seq=[s.Rational(c) for c in root_rows[it]]
                if any(int(t.q)%p==0 for t in seq):continue
                rcs=[int(t.p)*pow(int(t.q),-1,p)%p for t in seq]
            derivative=[(j+1)*cs[j+1] for j in range(len(cs)-1)]
            for a0 in range(p):
                if eva(cs,a0,p) or not eva(derivative,a0,p):continue
                c0=eva(rcs,a0,p) if degree else 0
                red=[]
                pw=[pow(a0,j,p) for j in range(mx+1)]
                for d,count in zip(abc,counts):
                    arr=[0]*(max(j for _,j in d)+1)
                    for (i,j),v in d.items():arr[j]=(arr[j]+(int(v)%p)*pw[i])%p
                    for _ in range(count):
                        for k in range(len(arr)-2,-1,-1):arr[k]=(arr[k]+c0*arr[k+1])%p
                        assert not arr[0]
                        arr=arr[1:]
                    red.append(trim(arr))
                if not any(len(red[i])-1==pols[i].degree()-counts[i] for i in nonzero):continue
                if normdeg(red,p)!=0:continue
                found=True
                break
            if found:break
        assert found, (it,counts)
        out.append((f.degree(),degree,killer))
    return out

def main():
    F,rs,Z,guards=gates(True)
    C,W,X=ring("w x",s.ZZ)
    def pair(f):
        return [C.from_dict({(j,i):c for (i,j),c in p.items()}) for p in intpair(f)]
    F=pair(F)[0].exquo(W**2*X**2*(X+1))
    G=[pair(v)[0] for v in guards]
    assert all(G) and tuple(reversed(F.degrees()))==(14,8)
    # Use a true polynomial common denominator instead of the fast product.
    def cleared(p):
        a,b=pair(Z)
        cs=[(n,d*b**i) for i,(n,d) in enumerate(map(pair,p))]
        l=C.one
        for _,d in cs:
            l=l.exquo(l.gcd(d))*d
        h=sum(n*a**i*l.exquo(d) for i,(n,d) in enumerate(cs))
        assert h
        for B in [*G,b,*(d for _,d in cs)]:
            while True:
                g=h.gcd(B)
                assert g
                if not any(g.degrees()):break
                h=h.exquo(g)
        return h
    r6,rU=map(cleared,rs)
    assert [tuple(reversed(p.degrees())) for p in (r6,rU)]==[(53,32),(52,31)]
    D,a=ring("x",s.ZZ)
    def p0(cs):return D.from_dict({(i,):c for i,c in enumerate(cs) if c})
    H=D.one
    for cs,e in FIXED:H*=p0(cs)**e
    for cs,e,_,_ in FIBRES:H*=p0(cs)**e
    h=H.degree()
    assert h==779
    def coeffs(p):
        rows=[{} for _ in range(p.degree()+1)]
        for (i,j),c in p.items():rows[i][(j,)]=c
        return [D.from_dict(r) for r in reversed(rows)]
    FC=coeffs(F)
    def pad(A,B,m,n):
        k=0
        while k<len(A) and not A[k]:k+=1
        ell=0
        while ell<len(B) and not B[ell]:ell+=1
        if k and ell:return 0
        if k==len(A) or ell==len(B):return 0
        d,_=dup_prs_resultant(A[k:],B[ell:],s.ZZ)
        if k:d*=(-1)**(k*n)*B[0]**k
        if ell:d*=A[0]**ell
        return d
    def normquot(R):
        m,n=F.degree(),R.degree()
        cap=int(n*F.degree(X)+m*R.degree(X))
        L=coeffs(R)
        start=1000
        def value(j):
            x=start+j
            Hx=H.evaluate(a,x)
            assert Hx
            r=pad([g.evaluate(a,x) for g in FC],[l.evaluate(a,x) for l in L],m,n)
            q,e=divmod(int(r),int(Hx))
            assert not e
            return q
        t=[value(j) for j in range(cap-h+1)]
        q,prod=D.zero,D.one
        for k in range(cap-h+1):
            d,rem=divmod(t[0],factorial(k))
            assert rem==0
            q+=d*prod
            prod*=a-start-k
            t=[v-u for u,v in zip(t,t[1:])]
        for j in range(cap-h+1,cap+1):
            assert q.evaluate(a,start+j)==value(j)
        return q
    n6,nU=map(normquot,(r6,rU))
    assert [p.degree()+h for p in (n6,nU)]==[845,824]
    assert n6.gcd(nU).degree()==0
    def dictionary(p):return {(j,i):c for (i,j),c in p.items()}
    report(checked_fibres_by_places([dictionary(p) for p in (F,r6,rU)],[dictionary(p) for p in G],ROOTS))
if __name__=="__main__":
    main()
