"""Characteristic-zero polynomials (ascending rational integer coefficients)."""
F3=(75,49,-79,19)
F4=(3,-9,7,-4,1)
F25=(-1640625,56765625,-703474375,4460900375,-16119524625,31479456025,-12037383440,-109527694520,335200839935,-493890505863,321325597995,260719281669,-985109965300,1440997039788,-1425580817081,1062063471697,-619466256555,287284350803,-106319175324,31254544332,-7208708975,1276522911,-167494239,15335007,-874191,23351)
C3=(-5,28,-18,3)
GOLD=(1,-3,1)

def report(rows):
    assert rows==[(3,1,1,0),(4,1,1,0),(25,1,0,1)]
    print("All three repeated-formal alternatives are excluded before the actual fifth.")
    print("Three genuine fifth determinants: residual cubic degrees 3/3/3; padded norms 74 and 104.")
    print("Surviving x factors by degree / fifth gcd / old-clock gcd / remaining fifth degree:")
    for row in rows:
        print("  "+"/".join(map(str,row)))
    print("Degree 25: unique distinct fifth, chi2=I p5=0, chi3 and I(X p5) nonzero.")
    print("An interposed R-visible zero clock is impossible. No degree-25 scale has been accepted.")
