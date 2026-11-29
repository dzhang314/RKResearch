#!/usr/bin/env python3
"""Regenerate eight complete finite-field polynomial Bezout certificates."""
from pathlib import Path
import replay
HEADER='''/-! Carry-free, coefficientwise Bezout identities for the actual primary and
auxiliary polynomials at all four large projected fields. Coefficients are digits
in base 2^20, low degree first. Each sum of two convolution coefficients is at
most (25+84+2)*40² < 2^20. On the right, 41*6999+40 < 2^20. Thus the checked
integer identities with bounded digits give the indicated polynomial identities
modulo p. The exact characteristic-zero ingress appears in the companion note. -/
namespace RKResearch.ERK11Dormant8QuarticFibre
set_option maxRecDepth 4096
set_option maxHeartbeats 0
def radix : Nat := 1048576
def bounded : Nat → Nat → Nat → Bool
| 0, v, _ => v==0
| n+1, v, m => v%radix < m && bounded n (v/radix) m
def same (p nA nB a b u v g correction : Nat) : Prop :=
   u*a+v*b=g+p*correction ∧
   bounded nA a p=true ∧ bounded nB b p=true ∧
   bounded nB u p=true ∧ bounded nA v p=true ∧
   bounded (nA+nB) g p=true ∧ bounded (nA+nB) correction 7000=true
instance (p nA nB a b u v g correction : Nat) :
    Decidable (same p nA nB a b u v g correction) := by unfold same; infer_instance

'''
def pack(a):return sum(int(x)<<(20*i) for i,x in enumerate(a))
def main():
    A,B,I,G,q=replay.setup();r0,r1,l0,l1=I[5:9]
    items=[(18,29,12,3,l0),(36,17,16,3,l1),(57,17,6,4,r0),(1751,41,20,4,None)]
    o=[HEADER];names=[]
    def thm(n,s):o.append('theorem '+n+' : '+s+' := by decide\n');names.append(n)
    for d,p,a,b,E in items:
        K,aa,bb,red,ev,sp=replay.u.residue(p,a,b);X,Y=map(sp,(A,B));lin=K([-bb,1])
        rows=[('Main',X,Y,lin**(2 if d==57 else 1))]
        if E is not None: rows.append(('Guard',X,sp(E),lin))
        if d==57:rows.append(('Deriv',X.derivative(),sp(E),lin))
        for tag,x,y,g in rows:
            h,u,v=x.xgcd(y);assert h==g
            k='k'+str(d)+tag;arr=[list(map(int,t.coeffs())) for t in (x,y,u,v,g)]
            a1,b1,u1,v1,g1=arr;corr=[]
            def atmul(x,y,k):return sum(xi*y[k-i] for i,xi in enumerate(x) if 0<=k-i<len(y))
            for j in range(len(a1)+len(b1)):
                t=atmul(u1,a1,j)+atmul(v1,b1,j)-(g1[j] if j<len(g1) else 0)
                q0,r=divmod(t,p);assert r==0 and 0<=q0<7000;corr.append(q0)
            for name,cs in zip('ABUVGH',arr+[corr]):o.append('def '+k+name+' : Nat := '+hex(pack(cs))+'\n')
            s=' '.join(k+h for h in 'ABUVGH');thm(k+'Bezout',f'same {p} {len(a1)} {len(b1)} '+s)
            rhs=(f'({b}^2)%{p}+(({p}-(2*{b})%{p})%{p})*radix+radix^2'
                 if (d==57 and tag=='Main') else f'({p}-{b})%{p}+radix')
            thm(k+'CommonRootPolynomial',k+'G='+rhs)
    thm('noCarryBounds','(25+84+2)*40^2<1048576 ∧ 41*6999+40<1048576')
    o.append('end RKResearch.ERK11Dormant8QuarticFibre\n')
    for n in names:o.append('#print axioms RKResearch.ERK11Dormant8QuarticFibre.'+n+'\n')
    Path(__file__).with_name('ERK11Dormant8QuarticFibre.lean').write_text(''.join(o))
if __name__=='__main__':main()
