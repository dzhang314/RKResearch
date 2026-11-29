#!/usr/bin/env python3
"""Complete ordered-field three-carrier, exactly-one-repeat boundary exclusion."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import flint,sys
from time import monotonic
from math import prod
F=flint.fmpq;P=flint.fmpq_poly;Z=flint.fmpz_poly
path=Path(__file__).resolve().parents[1]/'erk11-q10-dormant8-calibrated-carrier-clock'/'replay_erk11_dormant8_calibrated_carrier_clock.py'
sp=spec_from_file_location('u',path);u=module_from_spec(sp);sp.loader.exec_module(u)
# Use exact polynomial integral and anchors in variables a,b,x and a,b.
C=u.C;a,b,x=C.gens();aa,bb=u.aa,u.bb;o=u.one0
def kn(x,y):
    return 210*sum((x**i*u.N[i][j]*y**j for i in range(5) for j in range(5)),u.zero)
def form():
    for i in range(5):
        for j in range(5):
            assert sum(F(210*u.N[i][k],(k+j+2)*(k+j+3)) for k in range(5))==int(i==j)
    d=1-b;W=x**2*(x-a)**2;V=(1-x)**2*(x-d)**2
    P0=u.prim(W);Q0=u.it(V)-u.prim(V)
    J0=u.it(P0*Q0);H0=u.it(W*Q0);C2=u.it(x*W*Q0)
    K0=kn(a,d);D=u.dcol(K0*H0);N=u.dcol(K0*(C2-J0)+a**4*b**4/900)
    # R11 is in right derivative span. The two left probes are orthogonal
    # to the same nonzero R11. Derivative at own origin is E0, at own plateau Ed.
    E0=[u.one]*5
    Ed=[d**i-b*i*d**(i-1) if i else u.one for i in range(5)]
    def deriv(t,E):return 210*sum((t**(i+1)*u.N[i][j]*E[j] for i in range(5) for j in range(5)),u.zero)
    Fraw=a**4*kn(x,d)-x*x*(6*x*x-15*a*x+10*a*a)*K0
    Graw=deriv(x,E0)*deriv(a,Ed)-deriv(x,Ed)*deriv(a,E0)
    U=u.qdiv(Fraw,x-a);V2=u.qdiv(Graw,x*(x-a))
    assert U.degrees()[2]<=3 and V2.degrees()[2]<=3
    H,I0,I1=u.dcol(H0),u.dcol(u.it(W*V)),u.dcol(u.it(x*W*V))
    # Put z=N/D. The centred chronological primitive expressions need no
    # nonzero mixed signed mass assumption.
    Pbase=x*W-P0
    Mbase=x*W.derivative('s')
    Md=lambda f,g: u.dcol(f)*D-u.dcol(g)*N
    Mom=[Md(u.it(Mbase*V,k),u.it(W.derivative('s')*V,k)) for k in range(3)]
    A=Md(u.it(x*Mbase*Q0),u.it(x*W.derivative('s')*Q0))
    B=Md(u.it(x*Pbase*V),u.it(x*W*V))
    m=D*(I1-H)-I0*N
    R=m*m*Mom[2]-m*(A+B)*Mom[1]+A*B*Mom[0]
    geo=[aa,bb,D,N,N-aa*D,2*N-aa*D]
    seeds=[u.fs(U,N,D,3),u.fs(V2,N,D,3),R]
    # Deflate only factors of the known nonzero geometry above.
    res=[u.strip(t,geo) for t in seeds]
    assert D.degrees()==N.degrees()==(6,6)
    assert [q.degrees() for q,tr in res]==[(23,22),(21,21),(24,21)]
    assert [tr for q,tr in res]==[[],[(0,(1,0)),(1,(0,1))],[(1,(0,1)),(1,(0,1))]]
    assert all(res[i][0].gcd(res[j][0]).total_degree()==0 for i,j in [(0,1),(0,2),(1,2)])
    print('zDen,zNum and guards',D.degrees(),N.degrees(),[w.degrees() for w in geo],flush=True)
    print('raw -> deflated',[(x.degrees(),y.degrees(),tr) for x,(y,tr) in zip(seeds,res)],flush=True)
    for j in [0,1,2]:
        f=res[j][0]
        print('factors',j,[(v.degrees(),m) for v,m in f.factor()[1]],flush=True)
    print('pairwise gcd degrees',[res[i][0].gcd(res[j][0]).degrees() for i,j in [(0,1),(0,2),(1,2)]],flush=True)
    return D,N,geo,[t[0] for t in res]
def integer_result(A,B,label):
    a,b=map(u.ints,(A,B));p=1152921504606847009
    assert u.native_eval_interpolate(u.as_arrays(a),u.as_arrays(b),p)==u.mpoly_result(a,b,p)
    V=u.norm(A,B,label,cap=1200)
    return V
def factor_receipt(p):
    c,fs=p.factor()
    check=Z([c])
    for f,m in fs:check*=f**m
    assert check==p
    return fs

def simple_place(f,p,a0,b0):
    assert flint.fmpz(p).is_prime() and int(f[f.degree()])%p
    K,a,b,red,ev,sp=u.residue(p,a0,b0)
    fr=K([int(c%p) for c in f.coeffs()])
    assert fr.degree()==f.degree() and fr(a)==0 and fr.derivative()(a)!=0
    return K,a,b,sp,ev,int(fr.derivative()(a))

def projection():
    D,N,gs,eq=form()
    A,B,C=eq
    y=integer_result(A,B,'repeat eval and cross derivative')
    z=integer_result(A,C,'repeat eval and two-site primitive')
    assert [p.degree() for p in [y,z]]==[849,909]
    ledger=lambda p:sorted((f.degree(),m) for f,m in factor_receipt(p))
    assert ledger(y)==[(1,192),(4,21),(4,42),(24,9),(189,1)]
    assert ledger(z)==[(1,204),(4,15),(4,30),(24,9),(120,1),(189,1)]
    common=y.gcd(z)
    assert common.degree()==777
    fs=factor_receipt(common)
    assert sorted((f.degree(),m) for f,m in fs)==[(1,192),(4,15),(4,30),(24,9),(189,1)]
    ff={(f.degree(),m):f for f,m in fs}
    assert ff[1,192]==Z([0,1])
    for d,m,exact,removed,p,a0,md in [
        (4,15,(19,18,18),'none',19,15,(19,18,18)),
        (4,30,(22,21,21),'b',19,17,(19,21,21)),
        (24,9,(22,21,21),'D and N',17,5,(19,21,21))]:
        f=ff[d,m];f0=u.monic(P(f.coeffs()))
        cv,ev,gcd=u.number_field(f0);X,Y,Z0=map(cv,eq)
        assert (len(X)-1,len(Y)-1,len(Z0)-1)==exact
        if removed!='none':
            L=[P(),P([1])] if removed=='b' else gcd(cv(D),cv(N))
            assert len(L)==2
            for _ in range(3):X=u.divide_monic(X,L,f0)
        K,a,b,sp,ev,df=simple_place(f,p,a0,0)
        x,y,z=[u.cf_spec(v,K,a,p) for v in (X,Y,Z0)]
        assert x.degree()==len(X)-1 and (x.degree(),y.degree(),z.degree())==md
        assert x.gcd(y).gcd(z).degree()==0
        print('whole small fibre',d,m,'next monic coefficient',f0[d-1],'exact b degrees',exact,
          'three exact linear removals' if removed!='none' else 'no removals',removed,
          'place',(p,a0,df),'reduced b degrees',md,flush=True)
    f=ff[189,1]
    # Confirm the two geometric resultants reach a genuinely common exact root,
    # not just two unrelated pairs. This is optional for exclusion but useful.
    K,a,b,sp,ev,df=simple_place(f,17,10,5)
    A1,B1,C1=map(sp,eq);lin=K([-b,1])
    assert (A1.degree(),B1.degree(),C1.degree())==(22,21,21)
    assert A1.gcd(B1)==lin==A1.gcd(C1) and (df,int(A1.derivative()(b)))==(14,13)
    print('genuine common geometric width field degree 189, complete pair gcds and simple disk (17,10,5)',flush=True)
    K,a,b,sp,ev,df=simple_place(f,29,23,21)
    A1,B1,C1=map(sp,eq)
    assert (A1.degree(),B1.degree(),C1.degree())==(22,21,21)
    assert A1.gcd(B1)==K([-b,1]) and C1(b)==0
    assert (df,int(A1.derivative()(b)))==(11,17)
    assert list(map(ev,gs))==[23,21,27,14,2,16]
    print('full exact degree-189 ingress',(29,23,21,df,int(A1.derivative()(b))),flush=True)
    return K,a,b

def marks(K,a,b):
    X=K.gen();Y=1-X;d=1-b;z0=K([0])[0];one=K([1])[0]
    def it(V): return sum((V[j]/(j+1) for j in range(V.degree()+1)),z0)
    def J(V): return K([z0]+[V[j]/(j+1) for j in range(V.degree()+1)])
    W=X**2*(X-a)**2;V=Y**2*(X-d)**2;P=J(W);Q=it(V)-J(V)
    dt=lambda l,r:210*sum((l[i]*u.N[i][j]*r[j] for i in range(5) for j in range(5)),z0)
    l=lambda w:[w**(i+1) for i in range(5)]
    r=lambda w:[(1-w)*w**i for i in range(5)]
    J0=it(P*Q);H0=it(W*Q);C2=it(X*W*Q);K0=dt(l(a),r(d))/(a*b)
    z=(K0*(C2-J0)+a**4*b**4/900)/(K0*H0)
    M=(X-z)*W.derivative();PM=(X-z)*W-P
    H=it(PM*V);assert H==it(M*Q)
    x=it(X*M*Q)/H;y=it(X*PM*V)/H
    assert it((X-x)*(X-y)*M*V)==0
    h=a/2;e=1-b/2;loc=[a,z,d,h,e,x,y]
    assert len(set(map(int,loc)))==7 and all(u*(u-1)!=0 for u in [h,e,x,y])
    assert list(map(int,loc))==[23,22,9,26,5,14,15]
    adjust=lambda t:[v-P(t)*w/P(a) for v,w in zip(l(t),l(a))]
    ellh,ellz=map(adjust,(h,z))
    assert dt(ellz,r(d))==0
    fh=a*a/8;fa=-a*a/2;fz=z*z*(a-z)/a
    assert fh*fa*fz!=0
    def newT(t):
        ah=(t-a)*(t-z)/((h-a)*(h-z))
        az=(t-a)*(t-h)/((z-a)*(z-h))
        return [-ah*v/fh-az*w/fz+a*(t-a)*(t-z)*A/P(a)
                for v,w,A in zip(ellh,ellz,l(a))]
    py=H*(y-x)*M(y)/it((X-x)*M*V)
    def bare(t,v): return [w+(PM(t)-v)*a0/P(a) for w,a0 in zip(l(t),l(a))]
    Fx=-dt(bare(x,z0),r(d))/dt(newT(x),r(d))
    Fy=-dt(bare(y,py),r(d))/dt(newT(y),r(d))
    assert list(map(int,[Fx,Fy]))==[21,3]
    # Both responses live. Therefore the seven fixed separated active clocks
    # rule out zero first pool; nonzero first pool forces q=9.
    def interpolation(nodes,values):
        return sum((v*prod((X-j)*(one/(k-j)) for j in nodes if j!=k)
                      for k,v in zip(nodes,values)),K([0]))
    nod=[h,a,z,x];val=[fh,fa,fz,Fx]
    Qnone=interpolation(nod,val)
    assert int(Qnone(y))==17 and int(Qnone(y)-Fy)==14
    print('actual fixed clocks (a,z,d,h,e,x,y)',list(map(int,loc)),'F8,F10 and would-be cubic at F10',(21,3,17),
          'signed mixed H, actual left primitive at physical 10',tuple(map(int,[H,py])),flush=True)
    # The all-full remaining branch uses three exact ordinary degree-ten
    # cardinal tests to determine the monic right extra-clock quadratic.
    D0=prod(X-c for c in loc)
    def work(t):
        J,r=divmod(D0,X-t);assert r.is_zero()
        j=J*X*(X-1)
        return [it(X**i*j) for i in range(3)]
    rows=[]
    for w,v in [(h,fh),(x,Fx),(y,Fy)]:
        j0,j1,j2=work(w)
        rows.append([-v*j1,v*j0,-w*(w-1),-v*j2])
    det=rows[0][0]*(rows[1][1]*rows[2][2]-rows[1][2]*rows[2][1])-rows[0][1]*(rows[1][0]*rows[2][2]-rows[1][2]*rows[2][0])+rows[0][2]*(rows[1][0]*rows[2][1]-rows[1][1]*rows[2][0])
    assert int(det)==22
    assert [list(map(int,r)) for r in rows]==[[0,23,17,5],[9,24,21,14],[5,14,22,1]]
    sig,tau,gamma=[K([j])[0] for j in [6,24,19]]
    assert [sum((row[i]*v for i,v in enumerate([sig,tau,gamma])),z0) for row in rows]==[row[-1] for row in rows]
    U=X*X-sig*X+tau
    j0,j1,j2=work(e);Je=j2-sig*j1+tau*j0
    Fe=gamma*e*(e-1)/Je
    assert (int(Je),int(Fe))==(8,4)
    FR=(8*Fe/b**3)*Y*Y*(X-d)
    Qfull=interpolation([h,x,y,e],[fh,Fx,Fy,Fe])
    assert list(map(int,Qfull.coeffs()))==[24,14,10,17]
    quot,rem=divmod(Qfull-FR,U)
    assert list(map(int,FR.coeffs()))==[6,26,17,9]
    assert list(map(int,quot.coeffs()))==[12,8] and list(map(int,rem.coeffs()))==[20,13]
    print('actual selectors matrix det 22; (sigma,tau,gamma,Je)=(6,24,19,8); F_e=4; genuine ordinary residual',rem,flush=True)

def main():
    sys.set_int_max_str_digits(0); assert flint.__version__=='0.9.0'
    tick=monotonic()
    marks(*projection())
    print('complete ordered one-repeated-boundary exclusion, elapsed %.2f seconds'%(monotonic()-tick))
if __name__=='__main__':main()
