from itertools import permutations
from sample import K,roots,monic,P0,T
from sample import run as sample
from vertical import run as vertical
for ie,ia in permutations(range(5),2):
    e,a=roots[ie],roots[ia]
    mu=[v for v in roots if v!=a and v!=e]
    p=P0(monic(mu));t=a/2
    q,r=(p/p(t)-(T/t)**2*(2-T/t)).div(T-t)
    assert not r and q.degree()==2
    for name,vert,expect in [('first-spare','first',[4,0]),('distinct-spare','distinct',[2,0]),
                             ('repeat-spare','repeat',[8,0]),('repeat-raw','double',[13,0])]:
        m=q if vert=='distinct' else T-1
        assert sample(a,mu,name,m,K(-1))==(6,8,0)
        assert vertical(a,mu,vert,m)==expect
    assert vertical(a,mu,'infinity',T-1)==[0]
    print(f'earlier={ie}, later={ia}: four degree-(6,8) unit-gcd samples, zero vertical fibres, infinity case passed.',flush=True)
print('PASS: every two-canonical-by-seven case has finitely many real clocks through physical nine, apart from c2.')
