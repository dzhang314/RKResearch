"""Six dirties with one fixed mixed recipient; frozen upstream handles the original stage rows."""
import runpy,itertools
from collections import Counter
from pathlib import Path
s=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/check.py'))
R,X,zero=s['R'],s['X'],s['R'](0)
roots,fixed=s['roots'],s['fixed'];red=s['red'];p=s['p'];rat=s['rat']
def moment(coeff,j,z):return sum(v*q for v,q in zip(coeff,s['mom'](j,z)))
def val(coeff,y):return (coeff[2]*y+coeff[1])*y+coeff[0]
def small():
    cnt=Counter();md=0
    for t,a,u in itertools.product(roots,fixed,roots):
        tau=1-u*s['half'];g=s['gauss'](t);coeff=s['fit'](t,a,X)
        K=lambda z:sum(v*z**j*rat(1,j+2) for j,v in enumerate(coeff))
        guard=[*[X-z for z in [*fixed,*g,tau]],*[val(coeff,z) for z in [a,X,*g]]]
        guard=[(q,red(q)) for q in guard];assert all(q and v for q,v in guard)
        for w in roots:
            i,j,k=[moment(coeff,d,w) for d in (1,2,3)]
            cond=k-(tau+X)*j+tau*X*i
            if not a and w==t:
                # These are the original mixed-moment equations themselves.
                assert not cond
                E=red(K(tau));assert K(tau).degree()==E.degree()==2
                c=[red(y) for y in coeff];Lm=[red(v) for v in [*g,a,X]]
                assert all(E.gcd(v).degree()==0 for _,v in guard)
                for I in itertools.permutations(range(5),3):
                    vs=[Lm[z] for z in I]
                    if not vs[0]:continue
                    assert E.gcd(s['inlet'](*vs,*[val(c,v) for v in vs])).degree()==0
                    cnt['known_initial']+=1
                # If the free, sixth dirty clock is present, substitute any fresh constant into
                # its inlet numerator to prove it is not the zero polynomial over any root of E.
                for i0 in range(3):
                    for i1,i2 in itertools.permutations(range(5),2):
                        if i0!=0 and not Lm[i1]:continue
                        seen=False
                        for probe in (17,29,43,59):
                            vv=[Lm[i1],Lm[i2]];vv.insert(i0,probe)
                            if E.gcd(s['inlet'](*vv,*[val(c,v) for v in vv])).degree()==0:
                                seen=True;break
                        assert seen
                        cnt['free_initial']+=1
                cnt['exception']+=1
            else:
                for candidate in (K(tau),K(X)):
                    A=s['deflate'](candidate,guard)
                    assert A.gcd(red(cond)).degree()==0
                    cnt['clean_order']+=1
    assert cnt=={'clean_order':1700,'exception':25,'known_initial':1200,'free_initial':1300},cnt
    print("1,700 clean-order gcds; 25 origin/minimal cases reach the one quadratic parameter.")
    print("1,200 all-known first-three inlets excluded; 1,300 remaining inlets nonzero in the sixth clock.")
def main():
    count1=Counter();count2=Counter()
    for t,a,u in itertools.product(roots,fixed,roots):
        tau=1-u*s['half'];g=s['gauss'](t);forbid=[*fixed,*g,tau]
        # Known half is the extra purely dirty label, unknown X is the mixed clock.
        count1.update(s['test_parameter'](s['fit'](t,a,X),[*g,a,tau,X],forbid))
        # Known half is the mixed clock, unknown X the else unmapped purely dirty label.
        count2.update(s['test_parameter'](s['fit'](t,a,tau),[*g,a,tau,X],forbid))
    assert count1==count2=={'first_clean':20500,'fourth_dirty':61500},(count1,count2)
    print("Half dirty-only or half mixed: 41,000 first-clean and 123,000 fourth-dirty gcds; no case.")
    small()
if __name__=='__main__':main()
