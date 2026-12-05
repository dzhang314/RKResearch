"""A second kind of exact replay: residue valuations in Q(epsilon), not substitution of a small float."""
from near_order import *
from sympy.polys.fields import field
from sympy import QQ
def main():
    K,t=field('t',QQ)
    result={}
    for s in (2,3,4,5):
        c=[K.zero]+[t**(1<<(s-i)) for i in range(2,s+1)]
        A=[integ(c[:i],x) if i else () for i,x in enumerate(c)];b=integ(c,K.one);W=weight(A,b)
        grades={}
        for grade in range(1,s+2):
            vals=[];lead=[]
            for tau in trees(grade):
                e=K(W(tau))-(K.one/fac(tau) if grade<=s else K.zero)
                if not e:continue
                j=min(k[0] for k in e.numer);k=min(kk[0] for kk in e.denom)
                vals.append(j-k);lc=e.numer[(j,)]/e.denom[(k,)];lead.append((j-k,abs(lc)))
            assert not vals or min(vals)>=1
            grades[grade]=dict(trees=len(trees(grade)),identically_exact=len(trees(grade))-len(vals),
              minimum_nonzero_valuation=min(vals) if vals else None,largest_first_order_coefficient=str(max([cc for l,cc in lead if l==1]+[0])))
        e=(abs(1) if s%2 else -1)*b[0]*s*t**((1<<(s-1))-1)
        assert e.numer[(0,)]==e.denom[(0,)]
        result[s]=grades
    (B/'valuation-audit.json').write_text(json.dumps(result,indent=1,sort_keys=True)+'\n');print(result[5])
if __name__=='__main__':main()
