N=200
a=[0]*(N+1);a[1]=1
b=[0]*(N+1)
for n in range(1,N):
    b[n]=sum(d*a[d] for d in range(1,n+1) if n%d==0)
    x=sum(b[j]*a[n+1-j] for j in range(1,n+1))
    assert x%n==0
    a[n+1]=x//n
dp=[1]+[0]*(N-1)
for j in range(1,N):
    gain=[]
    for k in range((N-1)//j+1):
        q,r=divmod(k,a[j])
        gain.append((q+1)**(a[j]-r)*(q+2)**r)
    dp=[max(dp[i-j*k]*v for k,v in enumerate(gain) if j*k<=i) for i in range(N)]
assert dp[:21]==[1,2,3,4,6,8,10,12,16,20,24,32,40,48,60,72,84,96,120,144,168]
assert [dp[n-1] for n in (50,100,200)]==[14336,10616832,1082331758592]
print('Q(1..21):',*dp[:21])
for n in (50,100,200): print(f'Q({n}) = {dp[n-1]}')
