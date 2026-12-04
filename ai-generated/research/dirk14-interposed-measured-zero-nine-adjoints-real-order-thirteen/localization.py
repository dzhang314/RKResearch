from intereight import *
def eliminate(seed):
 w=eighth(seed)[0][-1];N=(1-n)/d;T=[N**(j+3)*(v/((j+2)*(j+3))-N/((j+3)*(j+4)))for j in range(4)]
 ms=[Z,-K(w)/nz(pb(w))]
 for j in range(1,6):ms.append(w*ms[-1]+mu[j])
 U=[ms[j+3]-(v+N)*ms[j+2]+v*N*ms[j+1]for j in range(4)]
 first=M([[T[j],U[j],U[j+1]]for j in range(3)]);nz(first.det());u,a,b=sole(first,T[1:]);ks=P([sum((pb[k]*ms[k-j]for k in range(j+1,5)),Z)for j in range(4)]);m6=[Z,-ks(u)/nz(pb(u))]
 for j in range(1,6):m6.append(u*m6[-1]+ms[j])
 W=[m6[j+3]-(v+N)*m6[j+2]+v*N*m6[j+1]for j in range(2)]
 err=nz(T[0]-a*W[0]-b*W[1]);return w,first.det(),u,err
if __name__=='__main__':
 for seed in ('.05773189','.84108462'):print('fifth, invertible determinant, forced sixth, failed constant moment:',*[z.str(11)for z in eliminate(seed)])
