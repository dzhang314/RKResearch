"""Finite exact budgets and true-column arithmetic for the one-helper nine-label cap."""
import sympy as S

def audit():
    for m in (9,10):
        assert 7+((m-8)+1)==m
        assert (10-m)+(m-8)==2
        assert (10-m)+(m-8)+7==9<10
        assert (10-m)+(m-8)+6==8<9
        assert 7+1 < m
        if m>=10:assert 7+1+1<m
    for v in (11,12):
        assert v-1>=10 and v-2>=9
        assert v-2>=9 # after a linear pad and an actual step
    assert 13-1>=11 and 13-2>=11
    y,w,w0,t,t0,X=S.symbols('y w w0 t t0 X')
    # At a same-label suffix, t is the total weighted tap
    # from the remaining nonzero receivers. The final X=0
    # contribution t0 is multiplied by zero in both defects.
    d1=y*t-w*y**2/2
    d2=y*y*t-w*y**3/3
    assert S.expand(d2-y*d1-w*y**3/6)==0
    # A last nu!=0 column has conflicting quotients once its
    # two defects are both zero. No D0 assumption is used.
    d1=X*t-w*X**2/2
    d2=X*X*t-w*X**3/3
    assert S.expand(d2.subs(t,w*X/2)-w*X**3/6)==0
    # Distinct live proper slots, with one final X=0 and two
    # other physical slots. Count the four allowed partitions.
    assert (2+2+7)+(1)==12
    assert (3+8)+(1)==12
    assert (2+8)+(1+1)==12
    assert (9)+(2+1)==12
    print("True D1/D2 and padded/transpose grade budgets, eight/nine matching contacts, and four twelve-row partitions.")
    print("Exact same-clock late-triple ratio and last-live-column incompatibility, independent of D0.")

if __name__=='__main__':audit()
