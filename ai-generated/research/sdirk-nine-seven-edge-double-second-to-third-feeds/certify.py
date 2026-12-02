"""Symbolic polynomial equalities in Z[a,b,c,d,x,y], and the missing scalar commutator by iterated primitives."""
from fractions import Fraction as F
from collections import Counter
def normalize(p):
 s=Counter()
 for m,c in p:s[m]+=c
 return dict(sorted((m,c)for m,c in s.items()if c))
def prod(a,b):return [(p+q,x*y)for p,x in a for q,y in b]
def neg(a):return [(p,-c)for p,c in a]
def sub(a,b):return a+neg(b)
def formulas():
 a,b,c,d,x,y=([ (5**i,1)]for i in range(6))
 axby=prod(a,x)+prod(b,y);cxdy=prod(c,x)+prod(d,y);dyx=sub(y,x)
 triples=[
 (sub(prod(y,a+b),axby),prod(dyx,a)),
 (sub(axby,prod(x,a+b)),prod(dyx,b)),
 (sub(prod(a+b,cxdy),prod(axby,c+d)),prod(dyx,sub(prod(a,d),prod(b,c))))]
 for s,t in triples:assert normalize(s)==normalize(t)
 return triples
def scalar(n):
 def add(a,b):return [v+w for v,w in zip(a+[F(0)]*max(len(b)-len(a),0),b+[F(0)]*max(len(a)-len(b),0))]
 def sub(a,b):return add(a,[-v for v in b])
 def s(f):return sub([F(0)]+[v/F(j+1)for j,v in enumerate(f)],f)
 def h(f):return sub([F(0)]+f,f)
 f=[F(0)]*n+[F(1)];v=s(f);p=s(s(h(v)));q=s(h(s(v)));r=h(s(s(v)));assert not any(add(sub(sub(p,q),q),r))
def main():
 t=formulas()
 for n in range(18):scalar(n)
 print('commutator check on 18 exact monomials; two complete homogeneous Cramer identities and one full literal 2x2 determinant expansion; nonzero collected monomial counts:',[len(normalize(f))for f,_ in t])
if __name__=='__main__':main()
