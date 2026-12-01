from scalar import exact,necessary_rank
from physical import raw,donor,literal
from inputs import span

if __name__=="__main__":
    span()
    data=exact()
    pre=raw(data)
    necessary_rank(data)
    N=donor(data,pre)
    literal(N,pre)
