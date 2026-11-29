"""Generate exact bivariate proof certificates for the fifth proper reverse clock.

The program supplies two explicit rational quotients for each reduction.
Lean checks the reductions by ring normalization; no SymPy conclusion is a premise.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "dirk13-eighteen-native-rational-root"))
from sympy import Poly, QQ, integrate, expand, Symbol
import lattice_program as lattice

a = lattice.a
X, k = a.X, a.k
R = QQ.poly_ring(k)
S = QQ.poly_ring(X)
raw = lambda f: Poly(f.as_expr().subs(a.jz, k), X, domain=R).as_expr()
p, m, pp, q, c, r, A, I, q5 = map(raw, (a.P, a.M, a.B, a.VQ, a.C, a.R, a.A, a.I, a.q5))
qk = a.F.as_expr()
jac = lambda f: integrate(f, X)
co = lambda f, i: Poly(f, X).nth(i)
T = lambda f: a.la*co(f, 3) + pp*co(f, 4) + c*co(f, 5)
L = T(p)-a.Kap-q
def at(z):
    z = QQ.from_sympy(z)
    n, d = z.numerator, z.denominator
    return f'({n}:ℝ)' if d == 1 else f'(({n}:ℝ)/{d})'

def dump(z, kname='K', yname='Y'):
    if not z:
        return '0'
    out = []
    for (u,v), val in Poly(z, k, X).terms(order='grevlex'):
        s = [at(val)]
        if u:
            s.append(kname if u==1 else f'{kname}^{u}')
        if v:
            s.append(yname if v==1 else f'{yname}^{v}')
        out.append('*'.join(s))
    return '(' + (' +\n    '.join(out)) + ')'

def quot(z, qk=qk, q5=q5):
    u, b = Poly(z, X, domain=R).div(Poly(q5, X, domain=R))
    v, c = Poly(b.as_expr(), k, domain=S).div(Poly(qk, k, domain=S))
    return u.as_expr(), v.as_expr(), c.as_expr()

values = dict(pAt=p,mAt=m,pJ=jac(p),mJ=jac(m),xpJ=jac(X*p),
              PAt=pp,QAt=q,CAt=c,RAt=r,AA=A,II=I,pT=T(p),mT=T(m),xpT=T(X*p),LAt=L)
normalAtoms = ('pAt','mAt','pJ','mJ','AA','II','mT','LAt')
code = [
    'import D13PhysicalGuardActual',
    'import Mathlib.Tactic.LinearCombination',
    '',
    'namespace RKResearch.Certified.Graded.DIRK13Tail',
    'open D13RationalRoot',
    'noncomputable section',
    'set_option maxRecDepth 30000',
    'set_option maxHeartbeats 50000000',
    'set_option linter.unusedVariables false',
    '',
    'def kRoot (K : ℝ) : ℝ := 22702080000*K^2+44209625600*K+199463751',
    'def vRoot (K Y : ℝ) : ℝ := Y^2+qa K*Y+qb K',
    'def kappa : ℝ := 5/4',
    'def lambdaH : ℝ := -18/25',
    '',
]
assert a.Kap == QQ.from_sympy(QQ.to_sympy(QQ(5,4))) or a.Kap == QQ(5,4)
assert a.la == QQ(-18,25)
for n,z in values.items():
    code += [f'def {n} (K Y : ℝ) : ℝ :=',f'  {dump(z)}','']
pEx=A-(T(X*p)-X*T(p)+(X-1)*a.Kap+X*q-r)
aq,ar=Poly(pEx,k,domain=S).div(Poly(qk,k,domain=S))
assert ar.is_zero
code += [
    'theorem inter_difference (K Y : ℝ) : II K Y=xpJ K Y-Y*pJ K Y := by',
    '  unfold II xpJ pJ',
    '  ring',
    '',
    'theorem action_difference (K Y : ℝ) (hk : kRoot K=0) :',
    '    AA K Y=xpT K Y-Y*pT K Y+(Y-1)*kappa+Y*QAt K Y-RAt K Y := by',
    '  simp only [AA,xpT,pT,kappa,QAt,RAt,kRoot] at *',
    f'  linear_combination {dump(aq.as_expr())}*hk',
    '',
    'theorem LAt_eq (K Y : ℝ) : LAt K Y=pT K Y-kappa-QAt K Y := by',
    '  unfold LAt pT kappa QAt',
    '  ring',
    '',
]
atomNF = {}
for n in normalAtoms:
    aq,bq,nf = quot(values[n])
    atomNF[n] = nf
    code += [
        f'private theorem nf_{n} (K Y : ℝ) (hk : kRoot K=0) (hv : vRoot K Y=0) :',
        f'    {n} K Y={dump(nf)} := by',
        f'  simp only [{n},kRoot,vRoot,qa,qb] at *',
        *([f'  linear_combination {dump(aq)}*hv + {dump(bq)}*hk'] if aq or bq else []),
        '',
    ]
u = atomNF
d = -u['II']-u['pAt']*u['AA']
Z = (u['mAt']*u['AA']**2*u['pJ']+
     d*u['AA']*u['mJ']-u['mAt']*u['II']*u['AA']*u['LAt']-
     u['II']*d*u['mT'])
U,V,NF=quot(Z)
assert NF == 0
code += [
    'def fifthNumerator (K Y : ℝ) : ℝ :=',
    '  let AN := AA K Y',
    '  let IN := II K Y',
    '  let D := -IN-pAt K Y*AN',
    '  mAt K Y*AN^2*pJ K Y+D*AN*mJ K Y-mAt K Y*IN*AN*LAt K Y-IN*D*mT K Y',
    '',
    '/-- Exact bivariate root reduction of the last fifth-proper read. -/',
    'theorem fifthNumerator_vanishes (K Y : ℝ) (hk : kRoot K=0) (hv : vRoot K Y=0) :',
    '    fifthNumerator K Y=0 := by',
    '  unfold fifthNumerator',
    '  dsimp only',
    '  rw ['+','.join(f'nf_{nm} K Y hk hv' for nm in normalAtoms)+']',
    '  simp only [kRoot,vRoot,qa,qb] at hk hv',
    f'  linear_combination {dump(U)}*hv + {dump(V)}*hk',
    '',
    '/-- The final two scalar fifth-proper conditions, with both geometric',
    'denominators made explicit. -/',
    'theorem fifth_paid (K Y A5 eta : ℝ) (hk : kRoot K=0) (hv : vRoot K Y=0)',
    '    (an : AA K Y≠0) (mn : mAt K Y≠0)',
    '    (hA : A5= -II K Y / AA K Y) (he : eta=(A5-pAt K Y)/mAt K Y) :',
    '    pJ K Y+eta*mJ K Y+A5*(LAt K Y+eta*mT K Y)=0 ∧',
    '    II K Y+A5*AA K Y=0 := by',
    '  have ha : A5*AA K Y= -II K Y := by rw [hA,div_mul_cancel₀ _ an]',
    '  have hem : eta*mAt K Y=A5-pAt K Y := by rw [he,div_mul_cancel₀ _ mn]',
    '  have hz : eta*mAt K Y*AA K Y= -II K Y-pAt K Y*AA K Y := by',
    '    rw [hem,sub_mul,ha]',
    '  constructor',
    '  · let a := AA K Y',
    '    let m := mAt K Y',
    '    have e : m*a^2*(pJ K Y+eta*mJ K Y+A5*(LAt K Y+eta*mT K Y))',
    '        =fifthNumerator K Y := by',
    '      change mAt K Y*(AA K Y)^2*_=fifthNumerator K Y',
    '      calc',
    '        _=mAt K Y*(AA K Y)^2*pJ K Y+(eta*mAt K Y*AA K Y)*AA K Y*mJ K Y+',
    '            mAt K Y*(A5*AA K Y)*AA K Y*LAt K Y+(A5*AA K Y)*(eta*mAt K Y*AA K Y)*mT K Y := by ring',
    '        _=_ := by rw [hz,ha,fifthNumerator]; ring',
    '    rw [fifthNumerator_vanishes K Y hk hv] at e',
    '    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero mn (pow_ne_zero _ an))',
    '  · rw [ha,add_neg_cancel]',
    '',
    '#print axioms action_difference',
    '#print axioms fifthNumerator_vanishes',
    '#print axioms fifth_paid',
    '',
    'end',
    'end RKResearch.Certified.Graded.DIRK13Tail',
]
Path(sys.argv[1]).write_text('\n'.join(code)+'\n')
