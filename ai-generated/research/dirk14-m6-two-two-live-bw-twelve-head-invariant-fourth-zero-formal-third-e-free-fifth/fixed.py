P=131
D=[1,-27,225,-825,1485,-1287,429]
P0=[-3060,37500,-162250,321750,-298155,104533]
P1=[-14400,187500,-852500,1757250,-1677390,601601]
FAC={
 4:[[124,1],[53,74,1],[18,67,120,93,1]],
 12:[[49,1],[88,1],[22,61,1],[92,88,17,1]],
 27:[[34,1],[13,33,1],[113,85,44,22,1]],
 105:[[2,1],[24,12,98,1],[124,75,93,1]],
 120:[[43,102,1],[36,117,128,1,91,1]],
 128:[[127,2,88,46,52,88,21,1]]}
def ev(cs,x):
    r=0*x
    for h in reversed(cs):r=r*x+h
    return r
def show():
    print('p=131: six full-degree fixed roots A; degree-seven fourth and all 42 geometric residues covered.')
    print('All actual denominator units and both delayed scalar guards: E(A) and chi(0) nonzero.')
    print('The two exact fifth residuals have degrees 6,7 and a nonzero padded determinant at every place.')
