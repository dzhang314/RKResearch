from hole4_exact import *

@lru_cache(None)
def branches(front):
    M,(H,W),(S,F,V,R,D,Sx,P4,tail),guards=setup(front)
    A,B,m,ha,hb,a,b,q,c,x,k=M.geometry
    Sa,Sb,Sc,Sx=[M.at(S,5,w) for w in (a,b,c,x)]
    Fc,Fx=[M.at(F,5,w) for w in (c,x)]
    cols=(None,(Sx,Fx),(Sa,Sb),(Sc,Fc))
    fs=[coeff(tail,4,0)]
    for P,Q0 in cols[1:]:
        fs.append(M.red(coeff(P,4,0)*coeff(Q0,4,1)-coeff(P,4,1)*coeff(Q0,4,0)))
    fs0=[M.strip(f,guards) for f in fs]
    assert [e for _,e in fs0]==[(0,0,0,0,0,0,0,2),(0,1,1,0,0,0,0,1),
                                (1,0,0,0,0,0,0,1),(0,0,0,1,1,0,0,1)]
    print(front,'guard centers exact degrees',[p.degrees()[3] for p in fs],
          'deflated',[(p.degrees()[3],e) for p,e in fs0],flush=True)
    f=[h for h,_ in fs0]
    assert all(p.degrees()[3]==9 for p in f)
    # The allowed eta=0 subcase was separately closed, and in this scoped chart eta != 0.
    # W(0) is identically zero in the A9 field as a proof of the centered gate.
    assert not M.division(coeff(W,4,0),f[0],3)[1]
    T0,E0,den=exact(front)
    J=M.prod(p**e for p,e in zip(f,(1,2,2,1)))
    G=M.quo(E0,J,3)
    assert G.degrees()[3]==31
    print(front,'exact Γ85= A9 B9² C9² D9 G31',flush=True)
    return M,(H,W),(S,F,V,R,D,Sx,P4,tail),guards,cols,tuple(f),G

if __name__=='__main__':
    for front in ('star','arithmetic'):branches(front)
