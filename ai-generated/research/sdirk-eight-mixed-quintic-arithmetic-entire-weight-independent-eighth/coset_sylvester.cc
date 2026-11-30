#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <cstring>
using u32=uint32_t; using u64=uint64_t;
struct Mod{
 u32 p, inv,R;
 explicit Mod(u32 p0):p(p0){u32 a=p;for(int j=0;j<5;++j)a*=2u-p*a;inv=0u-a;R=(u64(1)<<32)%p;}
 inline u32 add(u32 a,u32 b) const{u32 r=a+b;return r>=p?r-p:r;}
 inline u32 sub(u32 a,u32 b) const{return a>=b?a-b:p-(b-a);}
 inline u32 mul(u32 a,u32 b) const{u64 t=u64(a)*b;u32 m=u32(t)*inv;u64 h=(t+u64(m)*p)>>32;return h>=p?u32(h-p):u32(h);}
 inline u32 enc(u32 a) const{return (u64(a)<<32)%p;}
 inline u32 dec(u32 a) const{return mul(a,1);}
 u32 pw(u32 a,u32 n) const{u32 z=R;while(n){if(n&1)z=mul(z,a);a=mul(a,a);n>>=1;}return z;}
};
void ntt(std::vector<u32>&a,const Mod&m,u32 w,bool inv){
 const int n=a.size();for(int i=1,j=0;i<n;i++){int b=n>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j)std::swap(a[i],a[j]);}
 if(inv)w=m.pw(w,m.p-2);
 for(int l=2;l<=n;l<<=1){u32 h=m.pw(w,n/l);for(int j=0;j<n;j+=l){u32 q=m.R;for(int i=0;i<l/2;i++){u32 x=a[j+i],y=m.mul(q,a[j+i+l/2]);a[j+i]=m.add(x,y);a[j+i+l/2]=m.sub(x,y);q=m.mul(q,h);}}}
 if(inv){u32 ni=m.pw(m.enc(n),m.p-2);for(auto&x:a)x=m.mul(x,ni);}
}
u32 resc(const Mod&m,u32 *f0,int n,u32 *g0,int d){
 u32*f=f0,*g=g0;int N=n,D=d;while(n>=0&&!f[n])n--;while(d>=0&&!g[d])d--;
 if(n<0||d<0||(n<N&&d<D))return 0;u32 z=m.R;
 if(n<N){z=m.pw(g[d],N-n);if((d*(N-n))&1)z=m.sub(0,z);}
 if(d<D)z=m.pw(f[n],D-d);
 while(d>0){
  if((d*n)&1)z=m.sub(0,z);
  if(n<d){std::swap(f,g);std::swap(n,d);continue;}
  u32 inv=m.pw(g[d],m.p-2);for(int j=n-d;j>=0;j--){u32 q=m.mul(f[j+d],inv);if(q)for(int k=0;k<d;k++)f[j+k]=m.sub(f[j+k],m.mul(q,g[k]));f[j+d]=0;}
  int h=d-1;while(h>=0&&!f[h])h--;if(h<0)return 0;z=m.mul(z,m.pw(g[d],n-h));n=d;d=h;std::swap(f,g);
 }
 return m.mul(z,m.pw(g[0],n));
}
// row-major by s power: (ns+1)*(nt+1), no external state or files.
extern "C" int rk_res_alias(u32 p,int N,int n,int nt,const u32*A,int m,int mt,const u32*B,u32*out){
 if(p>=2147483648u||N<2||(N&(N-1))||((p-1)%N)||n+m>=600||n<=0||m<=0||nt>=N||mt>=N)return 1;
 Mod mo(p);u32 w=0;for(u32 a=2;a<1000;a++){u32 z=mo.pw(mo.enc(a),(p-1)/N);if(mo.pw(z,N/2)!=mo.R){w=z;break;}}if(!w||mo.pw(w,N)!=mo.R)return 2;
 std::vector<std::vector<u32>>fs(n+1,std::vector<u32>(N)),gs(m+1,std::vector<u32>(N));
 for(int j=0;j<=n;j++){for(int k=0;k<=nt;k++)fs[j][k]=mo.enc(A[j*(nt+1)+k]);ntt(fs[j],mo,w,false);}
 for(int j=0;j<=m;j++){for(int k=0;k<=mt;k++)gs[j][k]=mo.enc(B[j*(mt+1)+k]);ntt(gs[j],mo,w,false);}
 std::vector<u32>v(N);std::array<u32,600>F,G;
 for(int i=0;i<N;i++){for(int j=0;j<=n;j++)F[j]=fs[j][i];for(int j=0;j<=m;j++)G[j]=gs[j][i];v[i]=resc(mo,F.data(),n,G.data(),m);}
 ntt(v,mo,w,true);for(int i=0;i<N;i++)out[i]=mo.dec(v[i]);return 0;
}
