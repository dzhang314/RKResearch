"""Exact adjacent signed cofactor and its legal degree-five multiplier."""
from base_model import *

def W(F):
    return sum((coeff(F,4,i)*s**(i-1-j)*Q(1,j+1)
                for i in range(1,F.degrees()[4]+1) for j in range(i)),zero)

def I(F):
    return sum((coeff(F,4,i)*Q(1,i+1) for i in range(F.degrees()[4]+1)),zero)

L=ev(L4,s);L0=ev(L3,s)
S=(s-g)*L+u*L0;T=1+t*s+r*s*s
B=lambda A,D:A*W(D)-D*W(A)
assert all(not I(s**i*S) for i in range(3))
assert all(not I(s**i*L) for i in range(4))
assert W(S)==(s-g)*W(L)+u*W(L0)
assert B(L0,L)==Q(1,2800)
assert W(T*T*L)==T*T*W(L)
assert B(S,T*T*L)==u*T*T/Q(2800)
assert all(W(s**i*S)==s**i*W(S) for i in range(4))
print('Nonzero adjacent cubic coefficient: exact signed cofactor and cubics replayed.')
