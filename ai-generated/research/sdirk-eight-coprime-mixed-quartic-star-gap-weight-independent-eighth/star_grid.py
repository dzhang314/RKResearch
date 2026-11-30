"""Exact raw fixed-grade integer Sylvester sections, with two independent outside-grid checks."""
from star import *
def run():
 (F,A,B),_=planes();x=[proj(F,h,'star-quiet8-proper-'+str(i)) for i,h in enumerate((A,B))];G=x[0].gcd(x[1]);print('true original integer-grid STAR complete degrees/gcd/support',[h.degree() for h in x],G.degree(),[(f.degree(),e,str(f)[:65]) for f,e in G.factor()[1]],flush=True);return x,G
if __name__=='__main__':run()
