from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from flint import fmpz_mod_poly_ctx

base=Path(__file__).resolve().parent.parent
sym=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection'/'replay.py'
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
for path,man,sha in (
    (sym,'119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2',
         '6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'),
    (old,'7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9',
         '60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3')):
 assert sha256((path.parent/'SHA256SUMS').read_bytes()).hexdigest()==man
 assert sha256(path.read_bytes()).hexdigest()==sha
g={'__file__':str(old)}
with redirect_stdout(StringIO()):
 exec(compile(old.read_text().split('guard.update(D_at_late=',1)[0],str(old),'exec'),g)

src=sym.read_text().split('\nfrom pathlib import Path',1)[0]
sp=src.split('\n    pars=solve(',1)
assert len(sp)==2
before=sp[0]+'\n    self.late_sq=(b,col1,col2)\n    return\n'+sp[1][sp[1].index('\n def quo('):]
oldframe={}
exec(compile(before,str(sym),'exec'),oldframe)
p=47;P=fmpz_mod_poly_ctx(p);X=P.gen()
GF=oldframe['GF'](p)
for t,r in ((4,35),(45,27)):
 def eval0(q):
    return sum(int(c)*pow(t,i,p)*pow(r,j,p)for (i,j),c in q.to_dict().items())%p
 def at(q):
    den=eval0(q.d)
    assert den!=0
    return eval0(q.n)*pow(den,-1,p)%p
 f=g['Fcurve']
 assert eval0(f)==eval0(f.derivative(0))==eval0(f.derivative(1))==0
 leader=sum(int(c)*pow(t,i,p)for (i,j),c in f.to_dict().items()if j==36)%p
 assert leader!=0
 NU=P([at(v)for v in g['B10'].a])
 assert NU.degree()==2
 if t==4:assert NU==18*(X**2+34*X+35)
 else:assert NU==17*(X-11)*(X-7)
 print('residue pair / F r-leader / B10', (t,r),leader,NU)
 seen=[]
 for h,e in NU.factor()[1]:
    assert e==1
    if h.degree()==1:
        K=GF;arg=K(-int(h[0]))
    else:
        assert h.degree()==2 and h==X**2+34*X+35
        assert all(h(i)!=0 for i in range(p))
        poly=oldframe['Poly'].from_dict({(i,):int(v)for i,v in enumerate(h.coeffs())},
                                          (oldframe['symbols']('Z'),),domain=GF)
        K=oldframe['Ext'](poly);arg=K.generator
    A=oldframe['Chart'](K,K(t),K(r))
    R=A.init_rows([]);x=A.x
    b=A.quo(oldframe['det'](R,A.R.one),(x-1)*(x-2)**2*A.Q*A.T)
    assert b.degree()==2 and b.monic()==A.R.from_dict({(i,):K(int(v))for i,v in enumerate(NU.monic().coeffs())})
    for I in combinations(range(4),3):
        rr=[R[i]for i in I]
        d10=oldframe['det']([[z(arg)for z in row[:-1]]for row in rr],K.one)
        if d10==K.zero:continue
        dat=A.solve_rows(rr,arg)
        assert dat is not None and A.row_check(R,dat,arg)
        break
    else:raise AssertionError('no unit physical tenth solve')
    V=dat[0];W=A.P(arg)-A.m(arg)*V
    rhs,ma,mb=A.late_sq
    va,vb,vr=A.coe2(ma),A.coe2(mb),A.coe2(rhs)
    L=[[va[i],vb[i]]for i in range(2)]+[[V*A.R1(arg)-3*arg*W/2,V*A.R2(arg)+(arg-2)*W]]
    r0=vr+[V*V-V*A.R0(arg)]
    old_d=oldframe['det'](L[:2],K.one)
    for J in combinations(range(3),2):
        dd=oldframe['det']([L[i]for i in J],K.one)
        if dd==K.zero:continue
        k,u=oldframe['solve']([L[i]for i in J],[r0[i]for i in J],K.one)
        assert all(oldframe['dot'](row,[k,u])==c for row,c in zip(L,r0))
        break
    else:raise AssertionError('no unit augmented square pivot')
    if t==4:
        assert old_d==K.zero and J==(0,2) and dd==14-8*arg
        assert k==10-3*arg and u==2-22*arg
    else:
        assert old_d==19 and J==(0,1) and (k,u)==(5,34)
    print('X10 factor / lower rows / determinant', h,I,d10)
    print('old square det / paid square rows / determinant / k,u',old_d,J,dd,k,u)
    patch=src.replace('pars=solve(list(map(list,zip(s.coe2(col1),s.coe2(col2)))),s.coe2(b),one)',
          'pars=[self.K(PAID[0]),self.K(PAID[1])]')
    patch=patch.replace('vals=s.solve_rows(Rrows[:3],x10)','vals=s.solve_rows([Rrows[i]for i in ROW10],x10)')
    patch=patch.replace('    self.U=U.monic()', '    self.Uleader=U[4,]\n    self.U=U.monic()')
    patch=patch.replace('    return b12.monic(),out','    self.B12leader=b12[2,]\n    return b12.monic(),out')
    Q={'PAID':(k,u),'ROW10':I}
    exec(compile(patch,str(sym),'exec'),Q)
    C=Q['Chart'](K,K(t),K(r),arg)
    assert C.tau10==dat[1:] and C.v10==V and C.Uleader!=K.zero
    poly=Q['Poly'].from_dict(C.U.to_dict(),(Q['symbols']('Y'),),domain=K)
    LQ=Q['Ext'](poly)
    E=Q['Chart'](LQ,LQ(t),LQ(r),LQ(arg));y=LQ.generator
    ln=Q['norm_ext'](E.D11(y))
    assert ln!=K.zero
    solve0=Q['solve']; cal=[]
    def guarded(M,V,one):
       ans=solve0(M,V,one)
       if ans is not None:
          d=Q['det'](M,one);n=Q['norm_ext'](d)
          assert n!=K.zero
          cal.append((len(M),n))
       return ans
    Q['solve']=guarded
    B12,obs=E.stage12(y)
    bq=Q['norm_ext'](E.B12leader)
    assert bq!=K.zero and sum(len0==9 for len0,_ in cal)==3
    vals=[]
    for g0 in obs:
       v0,v1=E.coe2(g0%B12)
       v=v0*v0-v0*v1*B12.get((1,),LQ.zero)+v1*v1*B12[0,]
       z=Q['norm_ext'](v)
       assert z!=K.zero
       vals.append(z)
    if t==4:assert vals==[11*arg-10,20*arg+19,-arg-21]
    elif arg==11:assert vals==[46,39,38]
    else:assert arg==7 and vals==[40,29,45]
    print('eleventh leader / head norm / solve norms / twelfth leader norm',C.Uleader,ln,cal,bq)
    print('three original twelfth norms',vals,flush=True)
    seen.append(h.degree())
 assert sorted(seen)==([2]if t==4 else [1,1])
