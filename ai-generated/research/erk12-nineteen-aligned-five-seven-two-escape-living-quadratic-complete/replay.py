from itertools import combinations,permutations
from functools import reduce
import sympy as s
from flint import nmod_poly
p,S,R,T,U,X=s.symbols('p S R T U X')
def need(value,label):
    if not bool(value): raise RuntimeError(label)
D=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
G=3*p*p-4*S*p+6*R
DS=sum(c*(3*R)**j*S**(5-j) for j,c in enumerate([-1,20,-120,300,-330,132]))
M=s.expand(p**5*DS-(3*R)**3*(6*(3*R)**2-15*p*3*R*S+10*p*p*S*S)*D(p))
rem=s.rem(M,G,p)
need(s.degree(rem,p)==1,'linear marker remainder')
ra=s.Poly(s.expand(rem).coeff(p,1),S,R)
rb=s.Poly(s.expand(rem).coeff(p,0),S,R)
raw=s.resultant(G,rem,p)
F=s.cancel(raw/(6*R**5*(9*R-2*S*S)))
Fpoly=s.Poly(F,S,R)
need(all(c.q==1 for c in Fpoly.coeffs()) and Fpoly.total_degree()==10
     and s.degree(F,S)==8 and s.degree(F,R)==9,'exact marker quotient')
need(s.expand(raw-6*R**5*(9*R-2*S*S)*F)==0,'resultant factor')
print('exact quadratic marker resultant: degrees',Fpoly.total_degree(),s.degree(F,S),s.degree(F,R))
sym=s.Poly(F.subs(S,1),R).primitive()[1]
Fcenter=s.Poly(s.expand(F.subs({S:1+T,R:U+T/2},simultaneous=True)),T,U)
even0,odd0=0,0
for (i,j),coef in Fcenter.terms():
    if i%2==0: even0+=coef*X**(i//2)*U**j
    else: odd0+=coef*X**((i-1)//2)*U**j
need(s.expand(Fcenter.as_expr()-even0.subs(X,T*T)-T*odd0.subs(X,T*T))==0,'reflection split')
even=s.Poly(even0,X,U).clear_denoms()[1].primitive()[1]
odd=s.Poly(odd0,X,U).clear_denoms()[1].primitive()[1]
need((s.degree(even.as_expr(),X),s.degree(even.as_expr(),U))==(5,9),'even degree')
need((s.degree(odd.as_expr(),X),s.degree(odd.as_expr(),U))==(4,8),'odd degree')
el=s.Poly(s.resultant(even.as_expr(),odd.as_expr(),U),X).primitive()[1]
need(el.degree()==44 and el.TC()!=0,'centered resultant degree')
gT=s.Poly(el.as_expr().subs(X,T*T),T).primitive()[1]
need(gT.degree()==88 and sym.degree()==9,'two coefficient field degrees')
lead_even=s.Poly(even.as_expr(),U).LC()
lead_odd=s.Poly(odd.as_expr(),U).LC()
need(lead_even==365820364800 and lead_odd==670670668800,'constant U leaders')
print('symmetric degree',sym.degree(),'centered squared degree',el.degree(),'nonsymmetric degree',gT.degree())
def irreducible_factor_degree_certificate(poly,spec):
    possible=set(range(poly.degree()+1))
    coeffs=[int(z) for z in reversed(poly.all_coeffs())]
    for prime,want in spec:
        need(int(poly.LC())%prime,'good factor degree leading coefficient')
        f=nmod_poly(coeffs,prime)
        x=nmod_poly([0,1],prime)
        unit,fs=f.factor()
        need(f.gcd(f.derivative()).degree()==0,'squarefree good factor reduction')
        reconstructed=nmod_poly([int(unit)],prime)
        degrees=[]
        for g,multiplicity in fs:
            need(multiplicity==1,'squarefree factors')
            n=int(g.degree())
            # Independently verify each displayed finite irreducible factor
            # by the exact Frobenius/Rabin criterion.
            need((x.pow_mod(prime**n,g)-x)%g==0,'finite Frobenius')
            for d in s.factorint(n):
                need(g.gcd(x.pow_mod(prime**(n//int(d)),g)-x).degree()==0,'finite Rabin factor')
            reconstructed*=g
            degrees.append(n)
        need(reconstructed==f,'factor product')
        need(sorted(degrees)==want,'factor degree multiset')
        subset={0}
        for d in degrees: subset|={i+d for i in subset}
        possible&=subset
        print('irreducibility reduction',prime,sorted(degrees),'degree intersection size',len(possible))
    need(possible=={0,poly.degree()},'rational irreducibility degree intersection')
irreducible_factor_degree_certificate(sym,[(19,[1,8]),(23,[2,2,2,3])])
irreducible_factor_degree_certificate(gT,[(19,[9,9,11,11,22,26]),(23,[6,12,12,18,18,22]),(37,[4,84])])
def modrat(value,prime):
    value=s.Rational(value)
    need(int(value.q)%prime,'rational denominator')
    return int(value.p)%prime*pow(int(value.q)%prime,-1,prime)%prime
def eval_multi(poly,values,prime):
    result=0
    for inds,value in poly.terms():
        term=modrat(value,prime)
        for x,j in zip(values,inds):term=term*pow(x,j,prime)%prime
        result=(result+term)%prime
    return result
def poly_in_u(poly,x,prime):
    coeffs={}
    for (j,k),coef in poly.terms():
        coeffs[k]=(coeffs.get(k,0)+int(coef)%prime*pow(x,j,prime))%prime
    return nmod_poly([coeffs.get(k,0) for k in range(max(coeffs)+1)],prime)
def mmul(a,b,prime):
    c=[0]*(len(a)+len(b)-1)
    for i,aa in enumerate(a):
        for j,bb in enumerate(b):c[i+j]=(c[i+j]+aa*bb)%prime
    return c
def det3(m,prime):
    return sum((1 if j in [(0,1,2),(1,2,0),(2,0,1)] else -1)*
               m[0][j[0]]*m[1][j[1]]*m[2][j[2]]
               for j in permutations(range(3)))%prime
def good_place_gate(ss,rr,prime,want):
    sr=(2-ss)%prime;rrr=(1-ss+rr)%prime
    need(ss and sr and rr and rrr,'view coefficient units')
    ca=eval_multi(ra,(ss,rr),prime);cb=eval_multi(rb,(ss,rr),prime)
    da=eval_multi(ra,(sr,rrr),prime);db=eval_multi(rb,(sr,rrr),prime)
    need(ca and da,'primitive remainder leading units')
    pp=-cb*pow(ca,-1,prime)%prime;qq=-db*pow(da,-1,prime)%prime
    aa=3*rr*pow(ss,-1,prime)%prime;bb=3*rrr*pow(sr,-1,prime)%prime
    need((pp,qq,aa,bb,ca,cb,da,db)==want[:8],'actual pair residues')
    need((3*pp**2-4*ss*pp+6*rr)%prime==0 and
         (3*qq**2-4*sr*qq+6*rrr)%prime==0,'primitive residues')
    clocks=[pp,aa,(1-qq)%prime,(1-bb)%prime]
    need(len(set(clocks))==4,'four distinct physical clock residues')
    h=[rr,-ss%prime,1]
    for z in clocks:h=mmul(h,[-z%prime,1],prime)
    # rational exact interior Lobatto moment function: integral minus
    # both fixed endpoint contributions, for monomials degree <=11.
    mu=[(pow(k+1,-1,prime)-(1+(k==0))*pow(42,-1,prime))%prime for k in range(12)]
    mat=[[sum(v*mu[k+i+j] for k,v in enumerate(h))%prime for j in range(3)] for i in range(4)]
    determinants=[det3([mat[i] for i in subset],prime) for subset in combinations(range(4),3)]
    need(determinants[0]!=0 and determinants==want[8],'moment rank three')
    print('good place',prime,'S,R',ss,rr,'p,q,a,b',pp,qq,aa,bb,'remainder coefficients',ca,cb,da,db)
    print('moment matrix',mat,'minors',determinants)
prime=19;rr=7
need(int(sym.LC())%prime and int(sym.eval(rr))%prime==0 and int(sym.diff().eval(rr))%prime!=0,'symmetric good simple place')
good_place_gate(1,rr,prime,(3,3,2,2,13,18,13,18,[12,18,7,10]))
prime=41;tt=3;uu=16
need(int(gT.LC())%prime and int(gT.eval(tt))%prime==0 and int(gT.diff().eval(tt))%prime!=0,'centered good simple place')
need(int(lead_even)%prime and int(lead_odd)%prime,'integral U polynomials')
ge=poly_in_u(even,tt*tt%prime,prime);go=poly_in_u(odd,tt*tt%prime,prime)
need(ge.degree()==9 and go.degree()==8,'degree-preserving U specialization')
g=ge.gcd(go)
need(g==nmod_poly([-uu%prime,1],prime),'unique common U residue')
print('nonsymmetric good place T,U',tt,uu,'common residue factor degree',g.degree())
good_place_gate((1+tt)%prime,(uu+tt*pow(2,-1,prime))%prime,prime,(28,12,8,9,35,4,6,10,[26,0,16,12]))
print('complete characteristic-zero coefficient-field and moment rank certificate PASS')
