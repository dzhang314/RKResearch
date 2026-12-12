from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO

base=Path(__file__).resolve().parent.parent
src=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-centre-disc'/'replay.py'
assert sha256((src.parent/'SHA256SUMS').read_bytes()).hexdigest()=='898a5ef5533dd1d00d97c5d4bf0d1e69542c7cdfbabf5bbf91f63868c6c84754'
assert sha256(src.read_bytes()).hexdigest()=='995c296a5943f9fe5c6cabb8fe4739ea4023a90eef7cbb26661762736330289e'
z={'__file__':str(src)}
with redirect_stdout(StringIO()):
 exec(compile(src.read_text(),str(src),'exec'),z)
FF,A,F,Ms,p,P,hp,lcm,mins,reshape=(z[k]for k in
                         ('FF','A','F','Ms','p','P','hp','lcm','mins','reshape'))
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
def certify_irred(q,X,size):
 d=q.degree()
 assert d>0 and q.is_monic()
 z=X%q
 for k in range(1,d+1):
    z=z.pow_mod(size,q)
    if k<d and d%k==0:assert (z-X).gcd(q).degree()==0
 assert z==X%q

def remder(hh):
 def A(x0,R):
    return (((176*x0-110)*x0+20)*x0-1)%R
 ue=P([int(v)for v in hh.coeffs()])
 assert (P([int(c)for c in hp.coeffs()])%ue)==0
 da=(P([int(c)for c in hp.derivative().coeffs()])%ue).inverse_mod(ue)
 memo={}
 def lift(q):
    if q in memo:return memo[q]
    mm=p**q;R=fmpz_mod_poly_ctx(mm)
    up=R([int(k)for k in ue.coeffs()])
    x=R.gen()%up
    for j in range(1,q):
       step=p**j;z=A(x,up)
       assert all(int(k)%step==0 for k in z.coeffs())
       c=(-P([int(k)//step for k in z.coeffs()])*da)%ue
       x=(x+step*R([int(k)for k in c.coeffs()]))%up
    assert A(x,up)==R(0)
    memo[q]=(R,up,x)
    return memo[q]
 EK=fq_default_ctx(modulus=ue,var='u');RX=fq_default_poly_ctx(EK)
 tval=EK([int(v)for v in (P.gen()%ue).coeffs()])
 def rr(e):
    co=e.a.coeffs()
    if not co:return EK(0)
    d=lcm(*(int(q.denominator)for q in co))
    k=0;m=d
    while m%p==0:m//=p;k+=1
    T,H,y=lift(k+1)
    nn=T([int(v.numerator)*(d//int(v.denominator))for v in co])
    s=T(0)
    for i in range(nn.degree(),-1,-1):s=(s*y+nn[i])%H
    assert all(int(v)%p**k==0 for v in s.coeffs())
    return EK([int(v)//p**k*pow(m,-1,p)%p for v in s.coeffs()])
 pp=[EK(1)]
 for j in range(132):pp.append(pp[-1]*tval)
 def bm(d,dt=0,dr=0):
    rg=max(j for (i,j)in d)
    c=[EK(0)for i in range(rg+1)]
    for (i,j),v in d.items():
       if i>=dt and j>=dr:
          c[j-dr]+=EK(v%p)*(i if dt else 1)*(j if dr else 1)*pp[i-dt]
    return RX(c)
 ff=RX([rr(e)for e in FF])
 gg=RX([rr(e)for e in Aexact])
 f0,ft,fr=bm(F),bm(F,dt=1),bm(F,dr=1)
 assert f0.degree()==ff.degree()==36 and f0.monic()==ff.monic()
 assert gg.degree()==13 and gg.is_monic() and ff%gg==RX(0)
 mt,mr=[bm(d,dt=1)for d in Ms],[bm(d,dr=1)for d in Ms]
 tab=[];checked=0;prod=RX(1)
 for hh0,ex in gg.factor()[1]:
    certify_irred(hh0,RX.gen(),p**ue.degree())
    prod*=hh0**ex
    ff_t,ff_r=ft%hh0,fr%hh0
    code='rank3'
    if gg.derivative()%hh0==RX(0):code='G singular'
    elif ff_t==ff_r==RX(0):code='F singular'
    else:
       wm=reshape([(ff_r*a-ff_t*b)%hh0 for a,b in zip(mt,mr)])
       vv=[v%hh0 for v in mins(wm,3)]
       clue=next((i for i,v in enumerate(vv)if v!=RX(0)),None)
       if clue is None:code='tangent rank loss'
       else:code=('rank3',clue,str(vv[clue]),'free-t' if ff_r!=RX(0) else 'free-r')
    if ex==1:
       assert isinstance(code,tuple) and code[0]=='rank3' and ff_r!=RX(0)
       checked+=hh0.degree()
    else:
       assert ue==P.gen()+10 and hh0==RX.gen()+36 and ex==2 and code=='G singular'
    tab.append((str(hh0),hh0.degree(),ex,str(ff_r),code))
 assert prod==gg
 print('t factor',ue,'r factor table',tab,flush=True)
 return checked
Aexact=A
ut=P([int(c)for c in hp.coeffs()])
assert ut.gcd(ut.derivative()).degree()==0
td=ut.factor()[1]
assert sorted(q.degree() for q,e in td)==[1,2]
check=[0,0,0];pp=P(1)
for uu,ex in td:
 assert ex==1
 certify_irred(uu,P.gen(),p)
 pp*=uu
 check[uu.degree()]=remder(uu)
assert pp==ut.monic() and check==[0,11,13]
print('geometric discs with simple gcd root, unit F transverse derivative, and full tangent:',check[1]+2*check[2],'; additional beyond (37,18): 36')
