"""Coefficientwise sign and orientation check from literal native word legs (standard library)."""
from hashlib import sha256
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import json,runpy,sys
sys.dont_write_bytecode=True
parent=Path(__file__).resolve().parent.parent/'sdirk-eight-nine-chain-single-vertical-unique-parameters'
if len(sys.argv)>1: parent=Path(sys.argv[1])
helper=parent/'direct.py'; data=parent/'minors.json'
assert sha256(helper.read_bytes()).hexdigest()=='1d4d3c85d903f1ece16ff9b575e18428614b874269ba3b27adf784cef7e7cfc7'
assert sha256(data.read_bytes()).hexdigest()=='338f4802109382a26fba7493131be6edabbea21311dd87d96c43a56e018143cc'
p=runpy.run_path(str(helper)); P,G,V,A=map(p.__getitem__,['P','G','V','A'])
def original(phase,front):
    t,u=(phase*G,V*G) if front else (V*G,phase*G)
    # Ordinary-coordinate mark q in the regular leg.  The published
    # finite fourth clock is a in the nonvertical end's own coordinates.
    q=1-A if front else A
    shifts={'N':G,'C':P(0),'F0':G,'F1':G+t,'F2':G+2*t,'R0':1-G,'R1':1-G-u,'R2':1-G-2*u,'q':q}
    @lru_cache(None)
    def model(word,i):
        if not word:
            assert 40320%i==0
            return P(40320//i)
        a,*tail=word;tail=tuple(tail)
        inc=model(tail,i+1)
        return (inc.divided(i) if a=='N' else inc)-shifts[a]*model(tail,i)
    def coeff(t):
        return G**2*(3*t-2*G),4*t*G**2-(G**2+2*G*t-t**2)*(2*G-t)
    f,k=coeff(t);r,s=coeff(u)
    H=[(f,('N','F1')),(-k,('N','N'))];R=[(-r,('R1','N')),(-s,('N','N'))]
    compF=lambda letter:[(z,a+(letter,)) for z,a in H]
    compR=lambda letter:[(z,(letter,)+a) for z,a in R]
    E=[compF('N'),[(P(1),('F0','F1','F2'))] if front else compF('q')]
    B=[compR('N'),compR('q') if front else [(P(1),('R0','R1','R2'))]]
    def cell(i,j,w):
        if not front: i,j=j,i
        return sum((r*s*model(t+w+z,1) for r,t in E[j] for s,z in B[i]),P(0))
    def mat(w):return [[cell(i,j,w) for j in range(2)] for i in range(2)]
    T=mat(('N',)); M=mat(()); C=mat(('C',))
    def det(a):return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    def pol(a,b):return a[0][0]*b[1][1]+b[0][0]*a[1][1]-a[0][1]*b[1][0]-b[0][1]*a[1][0]
    return [det(T),pol(M,T),pol(C,T)]
def main():
    for row in json.loads(data.read_text()):
        x=row['x'];f=original(x,True);r=original(x,False)
        assert f[0]==r[0] and f[1]==r[1] and f[1]-f[2]==r[2]
        # Swap to the reflected clock matrix in the reverse orientation.
        for name,gates in [('front',f),('rear',[r[0],r[1],r[1]-r[2]])]:
            a=[(u.slice_a(1),u.slice_a(0)) for u in gates]
            for n,(i,j) in enumerate(combinations(range(3),2)):
                delta=a[i][0]*a[j][1]-a[j][0]*a[i][1]
                Q=P({(k,v_power,0):c for v_power,p in enumerate(row['sextics'][n]) for k,c in enumerate(p)})
                common=row['scalar']*G**(2*x+2)*V**3*(V-1)**2*(V-2)
                assert 64*delta==G**18*common*Q
            print('phase',x,name,': three affine gates; all three original scaled cross-products match the published sextics')
if __name__=='__main__':main()
