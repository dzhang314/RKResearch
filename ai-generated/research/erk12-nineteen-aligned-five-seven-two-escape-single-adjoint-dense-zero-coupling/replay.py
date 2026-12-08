from flint import nmod_poly
from itertools import permutations

def need(v,label):
    if not bool(v):raise RuntimeError(label)
p=113
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
roots=[x for x in range(p) if D(x)%p==0]
need(132%p and roots==[7,21,57,93,107],'complete fixed simple split')
I=lambda x:pow(int(x)%p,-1,p)
X=nmod_poly([0,1],p)
F=nmod_poly([0,-1,20,-120,300,-330,132],p)
out=[]
for xi in roots:
    eta=(1-xi)%p
    G,rem=divmod(F,X-eta)
    need(rem==0 and G.degree()==5,'actual shared quotient')
    S=(2-3*xi*I(2))%p
    R=(1-xi*I(2))*(1-xi)%p
    need(S and R,'unit fixed sum and product')
    q=3*R*I(S)%p
    H=3*X**2-4*S*X+6*R
    Z=X**5*G(q)-q**3*(6*q*q-15*X*q+10*X**2)*G
    need(H.degree()==2 and H.gcd(Z).degree()==0,'all common p roots excluded')
    out.append((xi,S,R,q))
need(out==[(7,48,15,8),(21,27,77,109),(57,86,71,80),(93,32,5,4),(107,11,28,59)],'all five fixed host fibres')
print('all five shared fits (xi,S,R,q):',out)
print('all five p-primitive/marker gcds are one mod113')
