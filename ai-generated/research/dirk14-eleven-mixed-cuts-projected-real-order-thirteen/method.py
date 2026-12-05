from cuts import *
from math import prod
def finish(verify=True):
    h=base_tableau(); D=cuts14(h); A0,b,c,L,VS,g=[h[k]for k in ('a','b','c','L','VS','gn')]
    y=[O-t for t in c];ell=[a*t for a,t in zip(b,g)];s=20
    def by(vec,k):return [a*t**k for a,t in zip(vec,y)]
    left=[by(b,5),by(ell,2),by(b,6),by(ell,3)];target=[[q/6 for q in by(b,6)],[Z]*s,[q/7 for q in by(b,7)],[Z]*s]
    Fc=M([v[:12]for v in VS]); Gc=M([r[-11:]for r in L+left]); F9=M([v[:9]for v in VS[:9]]); G7=M([r[-7:]for r in L]); G9=M([r[-9:]for r in L+left[:2]])
    print('first 9/12 and last 7/9/11 determinants',*[nz(v.det()).str(10)for v in (F9,Fc,G7,G9,Gc)])
    E=M(left);T=M(target);V=M(VS).transpose();a0=M(A0)
    rhs=(T-E*a0)*V;check([rhs[i,j]for i in range(4)for j in range(9)],'1e-55')
    u=Gc.solve(M([[Z]*4]*7+[[O if i==j else Z for j in range(4)]for i in range(4)]))
    w=Fc.solve(rhs.transpose()).transpose()
    dw=(u*w).tolist();ac=a0.tolist()
    for i,row in enumerate(dw,9):
        for j,q in enumerate(row):ac[i][j]+=q
    check(((E*M(ac)-T)*V).entries(),'1e-48')
    p10,q10,p11,_=D['physical'][:4]
    pivots=[p10[0][9],M([p10[1][10:12],q10[1][10:12]]).det(),p11[0][10],p11[1][11]]
    print('independent physical cut pivots',*[nz(v).str(11)for v in pivots])
    print('rectangular upper enclosures',*[ac[i][j].str(5)for i,j in [(9,10),(9,11),(10,11)]])
    for i in range(s):
        for j in range(i+1,s):
            if (i,j) in [(9,10),(9,11),(10,11)]:check([ac[i][j]],'1e-43');ac[i][j]=Z
            else: assert ac[i][j].is_zero()
    Ac=M(ac)
    # There is only one causal degree of freedom after fixing A on V7 and the seven rows.
    u13=[Z]*12+[O]+G7.solve(M([[-r[12]]for r in L])).entries()
    w13=Fc.solve(M([[-v[12]]for v in VS])).entries()+[O]+[Z]*7
    col=[z**7 for z in c];row0=dot(left[0],u13);rval=dot(w13,col);nz(row0);nz(rval)
    val=(dot(target[0],col)-dot(left[0],(Ac*M([[v]for v in col])).entries()))/(row0*rval)
    a=(Ac+M([[val*p*q for q in w13]for p in u13])).tolist();A1=M(a)
    for i in range(s): assert all(v.is_zero()for v in a[i][i+1:])
    check(((E*A1-T)*V).entries(),'1e-42');check((M(L)*(A1-a0)).entries(),'1e-42')
    check(((A1-a0)*M(VS[:9]).transpose()).entries(),'1e-42')
    cn=[t**7 for t in c];H=[cn,[gg*t**4 for t,gg in zip(c,g)]]+[(A1*M([[z]for z in v])).entries()for v in VS[9:]]
    er=(M(target[:2])-M(left[:2])*A1)*M(H).transpose();check([er[0,0]],'1e-47')
    print('residuals of the two cost-five rows on c^7, g c^4, A c^6, A(c^2 f), A g')
    for line in er.tolist():print('  ',*[v.str(10)for v in line])
    active=[cn,[gg*t**4 for t,gg in zip(c,g)]]+H[2:]
    im=[dot(r,u13)for r in left[:2]]; ex=[im[0]*er[1,j]-im[1]*er[0,j]for j in range(5)]
    print('remaining one-parameter direction, five transverse obstructions',*[nz(v).str(9)for v in im+ex])
    # Choose a certified square minor of the seventeen genuine V8 vectors.
    vv=VS+active;ix=list(range(15))+[19]
    sh=M([[v[j]for j in ix]for v in vv[:16]]).det()
    print('four independent marked annihilators and actual rank 16 at V8, 16x16 minor',nz(sh).str(12))
    check((M([by(ell,k)for k in range(4)])*M(vv).transpose()).entries(),'1e-45')
    print('last global correction parameter',val.str(11))
    stars=[]
    for k in range(13):
        vk=[z**k for z in c];row=[bw*z**(12-k)for z,bw in zip(c,b)];decl=dot(row,[dot(aa,vk)for aa in a])-O/(14*(k+1))
        check([decl],'1e-46');stars.append(decl)
    print('thirteen original one-star-child residuals, maximum outward radius',max(abs(t).upper()for t in stars).str(7))
    c4=[z**4 for z in c];ac4=[dot(rr,c4)for rr in a];ac7=[dot(rr,col)for rr in a];dstar=dot(b,[v*w for v,w in zip(ac4,ac7)])-O/560
    print('explicit original two-star defect b((A c^4)(A c^7)) - 1/560',nz(dstar).str(13))
    if verify:original(locals(),13)
    return locals()
if __name__=='__main__':finish()
