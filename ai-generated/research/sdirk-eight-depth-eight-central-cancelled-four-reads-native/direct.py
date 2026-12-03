"""Literal original word, nine-level and two-branch comparisons; no symbolic generator import."""
import argparse,ast
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--sources',type=Path);args=ap.parse_args()
S=args.sources or Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'

def form(r):
    text=(S/f'SDIRK8CentralForm{r}.lean').read_text()
    exp=text.split(' : K := ',1)[1].split('\n\nend ',1)[0].strip().replace('^','**')
    tree=ast.parse('('+exp+')',mode='eval')
    def atom(node,g,s,p):
        if isinstance(node,ast.Constant):assert isinstance(node.value,int);return node.value
        if isinstance(node,ast.Name):return {'g':g,'z':s,'p':p}[node.id]
        if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):return -atom(node.operand,g,s,p)
        assert isinstance(node,ast.BinOp)
        a=atom(node.left,g,s,p);b=atom(node.right,g,s,p)
        if isinstance(node.op,ast.Add):return a+b
        if isinstance(node.op,ast.Mult):return a*b
        assert isinstance(node.op,ast.Pow) and b>=0;return a**b
    return lambda g,s,p:atom(tree.body,g,s,p)

@cache
def word(w,n):
    if not w:return Fraction(1,n)
    k,a=w[0];v=word(w[1:],n+1)
    return (v/n if k=='N' else v)-a*word(w[1:],n)

def true(g,t,u,r):
    n=(('N',g),)
    def coeff(a):return g*g*(3*a-2*g),4*a*g*g-(g*g+2*g*a-a*a)*(2*g-a)
    d,e=coeff(t);D,E=coeff(u)
    return sum(l*h*word(i+n*r+j,1) for l,i in [(d,n+(('C',g+t),)),(-e,2*n)]
               for h,j in [(-D,(('C',1-g-u),)+n),(-E,2*n)])

def physical(f):
    a,b,c,d=f;level=[0,1,2,3,4,4,5,6,7,8]
    n=[[1+((i+j)%5) if level[i]>level[j]+1 else 0 for j in range(10)] for i in range(10)]
    for i,j,z in [(1,0,2),(2,1,-3),(3,2,4),(4,3,a),(5,3,b),(6,4,c),(6,5,d),
                  (7,6,-1),(8,7,2),(9,8,-3)]:n[i][j]=z
    one=[1]*10;out=[0,1,-2,0,5,0,0,-3,0,3]
    high=[0,0,0,-5,7,3,-2,0,5,1];low=[-4,2,0,5,5,-2,4,0,0,0]
    def forward(k,z):
        for _ in range(k):z=[sum(a*b for a,b in zip(row,z)) for row in n]
        return z
    def read(w,k,v):return sum(x*y for x,y in zip(w,forward(k,v)))
    q=a*c+b*d;pre=forward(3,one)[3];post=read(out,3,[0]*6+[1]+[0]*3)
    assert pre*post and q==read([0]*6+[1]+[0]*3,2,[0]*3+[1]+[0]*6)
    assert read(out,8,one)==post*q*pre
    assert read(out,5,high)==post*q*high[3]
    assert read(low,5,one)==low[6]*q*pre
    assert read(low,2,high)==low[6]*q*high[3]
    assert read(low,3,high)==0
    return q==0,0 in f,bool(a*c and b*d)
for r in [2,3]:
    F=form(r);cnt=0
    # After division by nonzero g^6 both expressions have g degree <=4+r;
    # their x and y degrees are <=3. Use independent signed nonzero g's.
    for g in [-4,-3,-2,-1,1,2,3,4][:5+r]:
        word.cache_clear()
        for x,y in product(range(-1,3),repeat=2):
            assert 40320*true(g,g*x,g*y,r)==g**6*F(g,x+y,x*y)
            cnt+=1
    print('middle',r,'literal full coefficient-degree grid:',cnt,'exact rooted reads vs frozen symmetric native coefficients')
flags=[physical(q) for q in product(range(-2,3),repeat=4)]
assert sum(a and c for a,b,c in flags)>0
print(len(flags),'physical covers,',sum(a for a,b,c in flags),'cancelled,',sum(a and c for a,b,c in flags),
      'with both path products live;',sum(b for a,b,c in flags),'with an individual central tap zero; original b has silent weights')
