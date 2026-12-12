from pathlib import Path
from flint import fmpz_poly
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc","1b6d0193de4b5c36d2f9ccedca03e364f145e4354a826e3a167a23f78434363a"]]
for name,sum0 in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==sum0
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='1db0aeaa4f234b382e7166268b24601aa20a5f1510e1da68c9a7c7b05524d660'
ns={'__file__':str(f)}
exec(compile(f.read_text().split('from flint import fmpq_poly,fmpz_poly',1)[0],str(f),'exec'),ns)
F,Ms=ns['F'],ns['Ms']
to=lambda a,k=0:fmpz_poly([a.get((k,j),0)for j in range(40)])
F0=to(F)
factors=F0.factor()[1]
print('exact F(0,r) factorization',[(h.degree(),e,str(h))for h,e in factors])
G=F0
for a in Ms:G=G.gcd(to(a))
print('exact all-axis common factorization',[(h.degree(),e,str(h))for h,e in G.factor()[1]])

from flint import fmpq_poly
from math import lcm
p=47
X=fmpq_poly([0,1])
zero=fmpq_poly()

def reduction(e,h,root):
 vals=e.coeffs()
 if not vals:return 0
 den=lcm(*[int(c.denominator) for c in vals])
 d=den
 k=0
 while d%p==0:d//=p;k+=1
 rr=root
 pk=p
 dd=int(h.derivative()(root))%p
 assert dd!=0
 for _ in range(k):
    a=int(h(rr))
    assert a%pk==0
    rr+=(-a//pk*pow(dd,-1,p)%p)*pk
    pk*=p
 n=sum(int(c.numerator)*(den//int(c.denominator))*pow(rr,i,pk)for i,c in enumerate(vals))%pk
 assert n%(pk//p)==0,(root,e)
 return n//(pk//p)*pow(d,-1,p)%p

for r in (19,28,36,42,43,45):
    hz=[h for h,e in factors if int(h(r))%p==0]
    assert len(hz)==1
    h=hz[0]
expect={
 (19,36):([ -8,-28,-10,11,77,38 ],3,[(7,[19,16,42,21],[24,34,24,34]),(37,[36,25,12,1],[8,27,8,27])]),
 (28,42):([ 2,1,2 ],1,[(46,[28,30],[44,31,44,31]),(46,[42,25],[45,5,45,5])]),
 (43,):([4,1],3,[(21,[43,0,1,41],[27,16,11,19])]),
 (45,):([2,1],2,[(11,[45,14,35],[6,32,6,32])])
}
for positions in expect:
    hz=[h for h,e in factors if all(int(h(r))%p==0 for r in positions)]
    assert len(hz)==1
    h=hz[0];hq=fmpq_poly(h)
    coeff,order,expected=expect[positions]
    assert h==fmpz_poly(coeff) and G%h==0
    rad=lambda e,r:reduction(e,h,r)
    F0r=fmpq_poly(F0.derivative())%hq
    d,iv,w=F0r.xgcd(hq)
    assert d.degree()==0
    iv=iv/d[0]
    assert all(rad(F0r,r)!=0 for r in positions)
    def mul(a,b,n):
      c=[zero]*(n+1)
      for i,d in enumerate(a[:n+1]):
       if d==0:continue
       for j,e in enumerate(b[:n+1-i]):
        if e!=0:c[i+j]=(c[i+j]+d*e)%hq
      return c
    def powers(a,n):
      arr=[[fmpq_poly(1)]+[zero]*n]
      for _ in range(36):arr.append(mul(arr[-1],a,n))
      return arr
    def ev(g,T,n):
      c=[zero]*(n+1)
      for (i,j),v in g.items():
       if i<=n:
        for k,w in enumerate(T[j][:n+1-i]):
         if w!=0:c[i+k]+=v*w
      return [u%hq for u in c]
    rr=[X%hq]
    for n in range(1,9):
      arr=powers(rr,n)
      rr.append((-ev(F,arr,n)[n]*iv)%hq)
      arr=powers(rr,n)
      assert ev(F,arr,n)==[zero]*(n+1)
      jet=[ev(g,arr,n) for g in Ms]
      if all(v[n]==0 for v in jet):continue
      assert all(v[:n]==[zero]*n for v in jet)
      assert n==order
      print('smooth first exact layer',positions,'degree',h.degree(),'order',n)
      for r,record in zip(positions,expected):
        a=ns['reshape']([rad(v[n],r)for v in jet])
        mi=[m%p for m in ns['mins'](a,3)]
        cs=[rad(v,r)for v in rr]
        assert (rad(F0r,r),cs,mi)==record and any(mi)
        print(r,'F_r',rad(F0r,r),'implicit r-series',cs,'minors',mi)
      break
    else:raise AssertionError(positions)
