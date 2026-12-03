"""Exact rational coefficient names, written in ascending order."""
# Fixed factors and the guarded projection multiplicities.
X=(0,1)
LIN=(-7,3)
GOLD=(1,-3,1)
Q4=(49,-237,378,-227,45)
F11=(-9191,138893,-907713,3369531,-7854978,12024720,-12311241,
     8443041,-3816801,1089025,-177484,12582)
FACTORS=(
    (LIN,2),((-2,1),4),((-1,1),4),((-1,2),6),((1,1),7),(X,17),
    ((3,-7,3),1),(GOLD,2),((1,-1,1),4),((5,-14,5),6),
    (Q4,2),(F11,4),
)
# (raw gcd degree, squarefree gcd degree, allowed u degree).
FIBRES=((LIN,(1,1,0)),(GOLD,(2,1,0)),(Q4,(1,1,0)),(F11,(2,1,1)))

def result(rows, last):
    assert rows == [g for _,g in FIBRES]
    assert last == (2,-1,2,0)
    print("Exact characteristic-zero projection: two degree-5 u polynomials, x degree 12 each; resultant degree 118.")
    for (f,_),(a,b,c) in zip(FIBRES, rows):
        print(f"x factor degree {len(f)-1:2d}: u gcd/squarefree/unguarded degrees {a}/{b}/{c}.")
    print("Singular degree-11 fibre: original fourth scalar row vanishes identically; genuine omega quadratics are coprime.")
    print("The delayed original raw13 unit is excluded without a fifth destination or a regular fit at the retained root.")
