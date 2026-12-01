"""Exact necessary first-receiver gates for an appended rough seventh old row."""
from pathlib import Path
import sys
from hashlib import sha256
from collections import Counter
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-two-real-lobatto'))
from build22 import (
    K,H,J,Z,O,dt,zer,e,pad,plus,scale,minus,ev,intp,transpose,elim,solve,
    span,in_span,reverse,nodal,intAt,rowAt,integral,merge
)
mesh=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]

def words(A):
    c=[sum(row,Z)for row in A]
    old={'':([O]*6,[O])}
    frontier=['']
    levels=[frontier]
    for n in range(1,5):
        F=[]
        for key in frontier:
            vec,p=old[key]
            old['L'+key]=([dt(row,vec)for row in A],intp(p))
            old['C'+key]=([a*b for a,b in zip(c,vec)],[Z]+p)
            F.extend(('L'+key,'C'+key))
        frontier=F
        levels.append(F)
    return old,levels

def coeff_expr(key,s,old):
    nu=len(key)-len(key.lstrip('C'))
    if nu==len(key):
        return zer(6)+[s**nu]
    assert key[nu]=='L'
    return scale(old[key[nu+1:]][0],s**nu)+[Z]

def low_projection(old,levels):
    ks=[k for L0 in levels for k in L0]
    low=ks[:-16]; high=ks[-16:]
    F=[];basis=[]
    for k in low:
        v=old[k][0]
        if not F or not in_span(v,F):
            F.append(v);basis.append(k)
    assert len(F)==6
    P=solve(transpose(F),transpose([old[k][0]for k in ks]))
    aa=dict(zip(ks,transpose(P),strict=True))
    for k,a in aa.items():
        assert [dt(a,z)for z in transpose(F)]==old[k][0]
    return basis,aa,low,high

def project_new(old,basis,alpha,k,s):
    a=alpha[k];A=coeff_expr(k,s,old)
    X=[coeff_expr(kj,s,old)for kj in basis]
    return [v-dt(a,w)for v,w in zip(A,transpose(X),strict=True)]

def test(A):
    # Columns 0..5 new row taps, column 6 = tau, column 7 = right side.
    E,I=elim(A,8)
    if 7 in I:return False,len(I),None
    if 6 in I:
        a=E[I.index(6)]
        if not a[7] and not any(a[j]for j in range(6)if j not in I):
            return False,len(I),None
    return True,len(I),(E[:len(I)],I)

def run(builder=reverse):
    stats=Counter();hits=[];csol=[]
    truthful=0
    for ai in range(1,7):
      for ri in (1,2,4,5):
        A,D=builder(mesh[ai],mesh[ri])
        old,levels=words(A)
        basis,alpha,low,high=low_projection(old,levels)
        for k in low:
            assert minus(old[k][1],[dt(row,old[k][0])for row in D])==zer(4)
        defects={k:minus(old[k][1],[dt(row,old[k][0])for row in D])for k in high}
        assert len(span(list(defects.values())))==2
        p0,p1=span([r for k,r in defects.items()if k[0]=='C'])
        for si,s in enumerate(mesh):
          rel={k:project_new(old,basis,alpha,k,s)for k in (*low,*high)}
          loweq=[r[:6]+[Z,-r[6]]for k in low if any(r:=rel[k])]
          loweq.append([O]*6+[Z,s])
          stats.update([("low rank",tuple(elim(loweq,8)[1]))])
          for li in range(1,6):
            l=mesh[li];stat=lambda tag:stats.update([tag])
            pay={k:ev(intp(defects[k]),l)for k in high}
            e0,e1=ev(p0,s),ev(p1,s);i0,i1=ev(intp(p0),l),ev(intp(p1),l)
            assert i0 or i1
            if (e0 or e1) and e0*i1==e1*i0:truthful+=1
            assert any(pay.values())
            K0={k:rel[k][:6]+[-pay[k],-rel[k][6]]for k in high}
            stat('first tested')
            u,rank,sdata=test(loweq+[row for k,row in K0.items()if k[0]=='C'])
            if not u:continue
            csol.append((ai,ri,si,li,rank))
            v,rank,data=test(loweq+list(K0.values()))
            if v:
                hits.append((ai,ri,si,li,rank))

    h=sha256(repr(hits).encode('ascii')).hexdigest()
    assert stats['first tested']==840 and truthful==0
    assert len(csol)==len(hits)==360
    assert Counter(t[-1]for t in hits)=={6:60,7:300}
    print('exact first gate choices:',stats['first tested'])
    print('exact candidates with truthful new cubic row:',truthful)
    print('rough decoder entrance: 360 guarded candidates (rank 7: 300; rank 6: 60)')
    print('ordered label/count digest:',h)
    return stats,csol,hits
if __name__=='__main__':
    run()
