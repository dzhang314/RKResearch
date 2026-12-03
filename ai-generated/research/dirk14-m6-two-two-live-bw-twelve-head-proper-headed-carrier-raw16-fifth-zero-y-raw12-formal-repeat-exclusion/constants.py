# In order of x, x+1, x-2, 2x-1, x^2-x+1, x^2-4x+1, x^2-3x+1.
GCD_EXP=((2,11,9,9,6,26,2),(0,0,9,9,6,12,2),
         (0,0,8,8,7,18,2),(0,0,9,9,7,20,4))
DEGREES=((158,191,379),(134,175,363),(205,120,393),(246,134,219))
BIDEGREES=(((11,5),(12,7),(22,15)),((8,5),(10,7),(20,15)),
           ((12,8),(8,4),(22,16)),((12,11),(8,5),(12,9)))

def report(rows):
    assert rows==[(list(BIDEGREES[j]),list(DEGREES[j]),0) for j in range(4)]
    print("Original formal repeat: one true sixth primitive and two independent degree-four matching moments.")
    for j,(_,d,g) in enumerate(rows):
        print(f"Formal position {('1','y','u','v')[j]}: padded norm degrees {','.join(map(str,d))}; golden omega gcd degree {g}.")
    print("All four original formal repeats at raw12 are excluded, only with the two fifth zeros.")
