"""Norm asymptotics in Q(epsilon), including all elementary-weight residuals through grade five."""
from three_fixed import *
from sympy.polys.fields import field
from sympy import QQ
def main():
    K,t=field('t',QQ);c=[K.zero,t,K(9)/20,K(3)/5,K.one];A=[integ(c[:i],x) if i else () for i,x in enumerate(c)];b=integ(c,K.one);W=weight(A,b)
    def vl(f):
        f=K(f)
        if not f:return None
        j=min(x[0] for x in f.numer);k=min(x[0] for x in f.denom);return (j-k,f.numer[(j,)]/f.denom[(k,)])
    ts=[(n,tau,vl(W(tau)*fac(tau)-1)) for n in range(1,6) for tau in trees(n)]
    entries=[(i+1,j+1,vl(z)) for i,row in enumerate([*A,b]) for j,z in enumerate(row)]
    v=min(v for n,tt,p in ts if p for v,a in [p]);q=min(v for i,j,p in entries if p for v,a in [p])
    E=max(abs(a) for n,tt,p in ts if p for vv,a in [p] if vv==v);M=max(abs(a) for i,j,p in entries if p for vv,a in [p] if vv==q)
    assert (v,E,q,M)==(1,QQ(4,11),-1,QQ(7,54));assert E*M==QQ(14,297)
    out=dict(normalized_max_error_over_all_17=str(E)+' * epsilon + O(epsilon^2)',maximum_raw_tableau_entry=str(M)+' / epsilon + O(1)',product_limit=str(E*M),
        all_normalized_residuals=[[n,str(tt),[p[0],str(p[1])] if p else None] for n,tt,p in ts],
        all_tableau_entries=[[i,j,[p[0],str(p[1])] if p else None] for i,j,p in entries],schema='nonzero entries: [valuation, leading coefficient]; output weights stored in row six')
    (B/'five-exact.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n');print(E,M,E*M)
if __name__=='__main__':main()
