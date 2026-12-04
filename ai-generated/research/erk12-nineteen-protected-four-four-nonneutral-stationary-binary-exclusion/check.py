from itertools import permutations
from ring import K,roots,monic,P0,T
from three import run as three
from two import run as two
for ie,ia in permutations(range(5),2):
    e,a=roots[ie],roots[ia]
    mu=[z for z in roots if z!=e and z!=a]
    p=P0(monic(mu))
    reduced,r=(p(a)*T**3-p*a**2*(2*T-a)).div(T-a)
    assert not r
    t=a/2
    half=p/(-p(a)/4)-(T/t)**2*(2-T/t)
    assert three(e,a,mu,T-a)==(0,0,0)
    assert three(e,a,mu,reduced)==(0,0,0)
    assert two(a,mu,'A',half)==0
    assert two(a,mu,'C',reduced)==0
    print(f'earlier={ie}, later={ia}: all 3-canonical and 2-canonical eighth/ninth-stage gates exclude.',flush=True)
print('PASS all 20 root orders; all 226 necessary real binary prefix shapes excluded.')
