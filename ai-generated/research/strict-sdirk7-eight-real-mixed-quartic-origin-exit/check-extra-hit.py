#!/usr/bin/env python3
"""Exact polynomial normal form and Bézout proof for the ten extra hits."""
import argparse
from math import lcm
from pathlib import Path
import sympy as s

z,v,X=s.symbols('z v X')

def coeff(f):
    if f.is_zero: return []
    return [int(f.nth(i)) for i in range(f.degree()+1)]

def mean(p):
    return s.expand(sum(c*z**k[0]/(k[0]+1) for k,c in s.Poly(p,X).terms()))

def read(modes,n):
    return s.expand(sum(a*b*z**(i+j)*s.Rational(
        int(s.factorial(i+n)*s.factorial(j)),int(s.factorial(i+j+n+1)))
        for i,a in enumerate(modes[0]) for j,b in enumerate(modes[1])))

def scaled_bezout(F,R):
    U,V,g=s.gcdex(F,R)
    assert g.as_expr()==1
    c=lcm(*(int(a.q) for a in U.all_coeffs()+V.all_coeffs()))
    U,V=[s.Poly(c*p.as_expr(),z,domain=s.ZZ) for p in (U,V)]
    assert U*F+V*R==s.Poly(c,z,domain=s.ZZ)
    return U,V,c

def run():
    rows=[]
    hrows=[]
    H=(s.S.One,-s.Integer(2),s.Rational(1,2))
    def adv(h):
        a,b,c=h
        return (-a,a-b,b/2-c,c/3)
    for v in (1,2):
        F=s.Poly(z**4-24*z**3+180*z*z-480*z+360 if v==1 else
                 z**4-20*z**3+120*z*z-240*z+120,z,domain=s.ZZ)
        K=tuple(map(s.Rational,(v*v*(v-1),-v*(v-2)*(2*v-1),s.Rational((v-2)*(v-1)**2,2))))
        T,L=read((H,adv(K)),0),read((H,adv(K)),1)
        a=(2*z-(3 if v==1 else 1))/3
        D=z/720 if v==1 else s.Rational(1,90)
        assert s.expand(a*T-z*L-D*F.as_expr())==0
        assert s.gcd(s.Poly(T,z,domain=s.QQ),F).degree()==0
        fixed=[s.Integer(1),a,z-1-2*v,z-1-v,z-1]
        for i,t in enumerate(fixed):
            P=s.Poly(420*mean(s.prod(3*(X-n) for n in fixed+[4-t])),z,domain=s.ZZ)
            Q,R=P.div(F)
            assert R.degree()==3 and Q.degree()<=2 and Q*F+R==P
            U,V,c=scaled_bezout(F,R)
            rows.append((v,i,coeff(Q),coeff(R),coeff(U),coeff(V),c))
            print(v,i,'integer extra hit remainder',coeff(R),'Bézout scalar',c)
        rat_candidates=set()
        for i,a in enumerate(fixed):
            for b in fixed[i+1:]:
                q=s.Poly(a-b,z)
                assert not q.is_zero
                rat_candidates.update(s.solve(q.as_expr(),z))
        values=sorted((q,F.eval(q)) for q in rat_candidates)
        assert [q for q,_ in values]==([0,2,3,4,6] if v==1 else [2,4,6,8,14])
        assert all(r!=0 for _,r in values)
        print(v,'fixed clock collision candidates (z,F(z))',values)
        f5=s.prod(X-n for n in fixed)
        f4=s.prod(X-n for n in fixed[1:])
        C=mean((X-3)*f5)
        scale=420*3**5
        A=s.Poly(scale*(mean((X*X-4*X)*f4)+2*C),z,domain=s.ZZ)
        B=s.Poly(scale*(mean(f4)-C),z,domain=s.ZZ)
        Q0,R0=(A+3*B).div(F)
        assert R0.is_zero and Q0*F==A+3*B
        QB,RB=B.div(F)
        assert RB.degree()==3 and QB*F+RB==B
        U,V,d=scaled_bezout(F,RB)
        hrows.append((v,coeff(Q0),coeff(QB),coeff(RB),coeff(U),coeff(V),d))
        print(v,'remaining head s=3 coefficient',s.factor(RB.as_expr()/scale),'Bézout scalar',d)
    return rows,hrows

def source(rows,heads):
    head_data=',\n   '.join('⟨'+', '.join(map(str,row))+'⟩' for row in heads)
    data=',\n   '.join('⟨'+', '.join(map(str,row))+'⟩' for row in rows)
    return f"""module
public import SDIRKSevenQuarticHitChecker

@[expose] public section

namespace RKResearch.Certified.MixedQuarticHits

def extraHitRows : List ReceiptRow :=
  [{data}]

theorem extraHitRows_indices :
    extraHitRows.map (fun x=>(x.v,x.i)) =
      [(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)] := by
  decide +kernel

theorem extraHitRows_checked : extraHitRows.all ReceiptRow.check=true := by
  decide +kernel

def originHeadRows : List HeadRow :=
  [{head_data}]

theorem originHeadRows_indices : originHeadRows.map HeadRow.v=[1,2] := by decide +kernel

theorem originHeadRows_checked : originHeadRows.all HeadRow.check=true := by decide +kernel

#print axioms extraHitRows_indices
#print axioms extraHitRows_checked
#print axioms originHeadRows_indices
#print axioms originHeadRows_checked

end RKResearch.Certified.MixedQuarticHits
end
"""

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',type=Path)
    ap.add_argument('--verify',type=Path)
    arg=ap.parse_args()
    text=source(*run())
    if arg.write:
        arg.write.write_text(text)
    if arg.verify:
        assert arg.verify.read_text()==text
