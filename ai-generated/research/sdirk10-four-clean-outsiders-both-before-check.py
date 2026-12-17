#!/usr/bin/env python3
"""Replay both exact four-outsider two-pool both-before checks.

By default read the sibling five-Gauss runner. Optionally pass a path to the
same pinned source. The provider and the checkout are never modified.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys


BASE = "399c4e74368752202fffe2d3c17c29f84fdf9df830bd5eea0bc88da7055f7409"
PATCHED = "35771636823cd4def70a09df9a937802748704263d685cf53a7e024258818adb"
MODE = "--four-clean-outsiders-late-dirty-lambda"
PROVIDER = "sdirk10-five-gauss-width15.py"

# Exactly the new function of frozen patch 2cbbc5143c158106... .
ADDITION = b'''def four_clean_outsiders_late_dirty_lambda():
    """Two pooled Kj labels; both later outsiders precede the sole late dirty."""
    from itertools import combinations
    receipt=[]

    def check(arith,f,_gauss_hull,old,gs,defects):
        plus,times,scale,norm2,basis,_=arith
        ap,ps,neg,pm,pe,strict,strip,paired=ap_distinct_outer_polynomials(arith)
        one=basis[0]
        def box(x):
            return scale(one,x)
        def minus(x,y):
            return plus(x,scale(y,-1))
        def line(x):
            return [box(-x),one]
        def hull(roots):
            H=[one]
            for x in roots:
                H=pm(H,line(x))
            return H

        v,w=old
        Jv,Jw=defects
        ga=q(nodes[0]*inv(gs[0]))
        front,U,m,grid,_,_,B0,*_=late_model(ga)
        assert gs==grid
        end=inv(ga)
        gauss=hull(gs)
        derivative=[scale(c,i) for i,c in enumerate(gauss) if i]
        # There is precisely one individually weighted site at each label.
        weights=solve([[q(x**i) for x in gs] for i in range(5)],
                      [q(end**i*inv(i+1)) for i in range(5)])
        assert all(weights)
        back=[q(end-x) for x in front]
        fourth=[x for x in gs if x not in back]
        assert len(fourth)==2
        def terminal_k(x):
            y=q(end-x)
            assert q(ev(B0,y)) and q(ev(m,y))
            gj=q(ev(U,y)) if y in front else q(ev(m,y)*inv(ev(B0,y)))
            assert gj
            return q(-2*weights[gs.index(x)]*gj)
        def old_product(x):
            return times(minus(box(x),v),minus(box(x),w))

        diff=minus(w,v)
        mp=strict(f)
        mv=pe(mp,v)
        assert norm2(mv) and norm2(Jv) and norm2(diff)
        cuts=[]
        for s,t in combinations(gs,2):
            hnodes=[x for x in gs if x not in (s,t)]
            H,D=hull(hnodes),hull((s,t))
            Hv,Hw=pe(H,v),pe(H,w)
            assert norm2(Hv) and norm2(Hw)
            ell=ap(ps([w,scale(one,-1)],times(Jv,Hw)),
                   ps([scale(v,-1),one],times(Jw,Hv)))
            Bbar=pm(H,ell)
            JB=[[]]+[scale(c,inv(i+1)) for i,c in enumerate(Bbar)]
            ell_den=times(diff,times(Hv,Hw))
            # Cleared first actual probe, exactly deflated at the old outsiders.
            A=strip(ap(ps(mp,times(ell_den,Jv)),neg(ps(Bbar,mv))),(v,w))
            assert len(A)==3
            for four in fourth:
                a,b=[x for x in back+[four] if x in hnodes][:2]
                (e,)=set(hnodes)-{a,b}
                Q0=hull((a,b))
                ka,kb=terminal_k(a),terminal_k(b)
                ca=times(times(box(ka),pe(derivative,box(a))),old_product(a))
                cb=times(times(box(kb),pe(derivative,box(b))),old_product(b))
                Lden=scale(times(ca,cb),b-a)
                Lbar=ap(ps([box(b),scale(one,-1)],cb),ps(line(a),ca))
                caJ=scale(times(pe(D,box(a)),pe(JB,box(a))),ka)
                cbJ=scale(times(pe(D,box(b)),pe(JB,box(b))),kb)
                C=times(plus(caJ,cbJ),scale(old_product(e),(e-a)*(e-b)))
                J=pe(JB,box(e))
                slope=plus(times(C,pe(Lbar,box(e))),times(Lden,J))
                # S times the actual quadratic, using the affine residue
                # without inverting S or the cofactor scale.
                W=ap(ps(Q0,slope),neg(ps(Lbar,times(C,pe(Q0,box(e))))))
                cuts.append(paired(A,W,2,2))
        receipt.append((ga,prod_nonzero(cuts,20)))

    _ap_both_late_clean_clean_at(check,(1000033,(264181,457184,500017,542850,735853)))
    assert len(receipt)==4
    print("Width15 four clean-output outsiders, two pooled Kj, late dirty after both")
    print("80 true terminal-cofactor/first-later padded norms at p1000033:",receipt)


'''


def replace_once(source, old, new):
    assert source.count(old) == 1, "frozen hunk anchor is not unique"
    return source.replace(old, new, 1)


def patched_source(source):
    assert sha256(source).hexdigest() == BASE, "incorrect five-Gauss provider hash"
    head = b"def ap_both_late_clean_clean(consume=None):\n"
    source = replace_once(
        source,
        head + b"    place(10079,(613,2326,5040,7754,9467))",
        head
        + b"    return _ap_both_late_clean_clean_at(consume,(10079,(613,2326,5040,7754,9467)))\n\n\n"
        + b"def _ap_both_late_clean_clean_at(consume,coefficient_place):\n"
        + b"    place(*coefficient_place)",
    )
    anchor = b"def reflected_fifth_e5_frame_cuts(frame):"
    source = replace_once(source, anchor, ADDITION + anchor)
    dispatch = b'elif "--ap-both-late-clean-clean" in argv[1:]:'
    source = replace_once(
        source,
        dispatch,
        b'elif "' + MODE.encode("ascii") + b'" in argv[1:]:\n'
        b"    four_clean_outsiders_late_dirty_lambda()\n" + dispatch,
    )
    assert sha256(source).hexdigest() == PATCHED, "incorrect in-memory postimage hash"
    return source


DISPATCH = b'\nif "--three-distinct-outsiders-three-early-ap-regular-repeated-gauss-fourth" in argv[1:]:'


def middle_dirty(bank):
    receipt=[]
    def check(arith, f, unused_gauss_hull, old, gs, defects):
        plus,times,scale,norm2,basis,_=arith
        ap,ps,neg,pm,pe,strict,strip,paired=bank["ap_distinct_outer_polynomials"](arith)
        one=basis[0]

        def box(x):
            return scale(one,x)

        def minus(x,y):
            return plus(x,scale(y,-1))

        def line(x):
            return [box(-x),one]

        def hull(roots):
            out=[one]
            for x in roots:
                out=pm(out,line(x))
            return out

        v,w=old
        Jv,Jw=defects
        q,inv=bank["q"],bank["inv"]
        ga=q(bank["nodes"][0]*inv(gs[0]))
        dirty=[1,q(inv(2)*inv(ga)),q((1-ga)*inv(ga))]
        assert len(set(dirty))==3 and all(x in gs for x in dirty)
        G=hull(gs)
        Gv,Gw=pe(G,v),pe(G,w)
        m=strict(f)
        mv=pe(m,v)
        W=strict(m)
        Wv,Ww=pe(W,v),pe(W,w)
        diff=minus(w,v)
        assert all(norm2(x) for x in (diff,mv,Jv))
        results=[]
        for s,t in combinations(gs,2):
            H=hull(x for x in gs if x not in (s,t))
            Hv,Hw=pe(H,v),pe(H,w)
            assert norm2(Hv) and norm2(Hw)
            ell=ap(ps([w,scale(one,-1)],times(Jv,Hw)),
                   ps([scale(v,-1),one],times(Jw,Hv)))
            Bbar=pm(H,ell)
            den=times(diff,times(Hv,Hw))
            A=strip(ap(ps(m,times(den,Jv)),neg(ps(Bbar,mv))),(v,w))
            assert len(A)==3
            for d in dirty:
                # The actual same-clock dirty difference forces b(d)=0
                # in the F5 clean fit cP+b(X)j of N^2 f-mu^2 p.
                D=pm(Bbar,line(d))
                Dv,Dw=pe(D,v),pe(D,w)
                cP=minus(times(Dv,Ww),times(Wv,Dw))
                cD=minus(times(Wv,Gw),times(Gv,Ww))
                cW=minus(times(Gv,Dw),times(Dv,Gw))
                R=strip(ap(ap(ps(G,cP),ps(D,cD)),ps(W,cW)),(v,w))
                assert len(R)==4
                results.append(paired(A,R,2,3))
        receipt.append((ga,bank["prod_nonzero"](results,30)))


    bank["_ap_both_late_clean_clean_at"](check,(1000033,(264181,457184,500017,542850,735853)))
    assert len(receipt)==4
    print("Width15 four clean-output outsiders, two pooled Kj, literal seventh dirty")
    print("120 actual dirty-copy/first-later padded norms at p1000033:",receipt)


def main():
    if not __debug__:
        raise SystemExit("Run this checker without Python -O.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path, nargs="?",
                        default=Path(__file__).with_name(PROVIDER))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--after-both", action="store_true", help="only the original 80-norm replay")
    modes.add_argument("--middle-dirty", action="store_true", help="only the literal row-seven replay")
    args = parser.parse_args()
    path = args.provider
    source = patched_source(path.read_bytes())
    if args.after_both:
        original_argv = sys.argv
        try:
            sys.argv = [str(path), MODE]
            exec(compile(source, str(path), "exec"), {"__name__": "__main__", "__file__": str(path)})
        finally:
            sys.argv = original_argv
        return
    assert source.count(DISPATCH) == 1
    bank = {"__name__": "pinned_sdirk10_provider", "__file__": str(path)}
    exec(compile(source.split(DISPATCH, 1)[0], str(path), "exec"), bank)
    if not args.middle_dirty:
        bank["four_clean_outsiders_late_dirty_lambda"]()
    middle_dirty(bank)


if __name__ == "__main__":
    main()
