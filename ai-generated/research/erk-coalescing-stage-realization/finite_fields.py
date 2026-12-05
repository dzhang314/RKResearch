"""Finite prime field spot checks at the sharp cardinality boundary; proof is field-general."""
from coalescing import *
def red(x,p):return int(x.numerator)*pow(int(x.denominator)%p,-1,p)%p
def mod_weight(tab,p):
    A,b=tab;s=len(b);AA=[[(j,red(c,p)) for j,c in enumerate(r) if c] for r in A];bb=list(map(lambda v:red(v,p),b))
    @cache
    def ph(t):return [1]*s if not t else [math.prod(a)%p for a in zip(*(ax(u) for u in t))]
    @cache
    def ax(t):
        vv=ph(t);return [sum(c*vv[j] for j,c in r)%p for r in AA]
    return lambda t:sum(c*v for c,v in zip(bb,ph(t)))%p
def main():
    out={}
    for ch in (5,7,11):
        P=ch+2;w=mod_weight(finite_stencil(P-3),ch);cnt=0
        for nu in range(1,P+1):
            for tau in trees(nu):
                assert w(tau)==red(limiting(tau),ch);cnt+=1
        tk=lambda k:((tuple(leaf for _ in range(k)),),)
        assert red(limiting(tk(1)),ch)==pow(24,-1,ch) and red(limiting(tk(ch)),ch)==0
        assert all(pow(n,ch,ch)==n for n in range(ch))
        out[ch]=dict(last_feasible_grade=P,explicit_stages=P,distinct_rooted_tree_checks=cnt,
          first_impossible_grade_any_RK=ch+3,forced_moment_degree1_mod_prime=red(limiting(tk(1)),ch),forced_moment_degree_q_mod_prime=0)
    (B/'finite-fields.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n');print(out)
if __name__=='__main__':main()
