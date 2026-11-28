// Independent GMP replay of the integer coefficient tower.
#include <gmpxx.h>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <functional>
#include <map>
#include <tuple>
#include <utility>
#include <algorithm>
using Z=mpz_class;
using V=std::array<Z,12>;
using Row=std::array<V,15>;
using Mat=std::array<V,12>;
using Ex=std::array<int,3>;
V one(){V x{};x[0]=1;return x;}
bool nz(const V& a){return std::any_of(a.begin(),a.end(),[](const Z& x){return x!=0;});}
V sum(V a,const V& b){for(int i=0;i<12;i++)a[i]+=b[i];return a;}
void axpy(V& a,const V& b,const Z& k,bool sub=false){
  if(!k)return;
  for(int i=0;i<12;i++)if(b[i]){
    if(sub)mpz_submul(a[i].get_mpz_t(),b[i].get_mpz_t(),k.get_mpz_t());
    else mpz_addmul(a[i].get_mpz_t(),b[i].get_mpz_t(),k.get_mpz_t());
  }
}
struct Ring{
  std::array<Z,3> R;
  std::array<std::array<Z,3>,2> G;
  std::array<std::array<Z,6>,2> A;
  std::map<Ex,V> memo;
  std::array<std::array<V,12>,12> T;
  static Ex ex(int i){return {i/6,(i%6)/3,i%3};}
  V reduce(Ex e){
    if(auto q=memo.find(e);q!=memo.end())return q->second;
    auto [a,g,r]=e; V z{};
    if(a>=2){
      for(int i=0;i<2;i++) for(int j=0;j<6;j++)
        if(A[i][j])axpy(z,reduce({a-2+i,g+j/3,r+j%3}),A[i][j],true);
    }else if(g>=2){
      for(int i=0;i<2;i++) for(int j=0;j<3;j++)
        if(G[i][j])axpy(z,reduce({a,g-2+i,r+j}),G[i][j],true);
    }else if(r>=3){
      for(int i=0;i<3;i++)if(R[i])axpy(z,reduce({a,g,r-3+i}),R[i],true);
    }else z[6*a+3*g+r]=1;
    return memo[e]=z;
  }
  void init(){
    for(auto& x:R)std::cin>>x;
    for(auto& r:G)for(auto& x:r)std::cin>>x;
    for(auto& r:A)for(auto& x:r)std::cin>>x;
    for(int i=0;i<12;i++)for(int j=0;j<12;j++){
      auto a=ex(i),b=ex(j);
      T[i][j]=reduce({a[0]+b[0],a[1]+b[1],a[2]+b[2]});
    }
  }
  V mul(const V& a,const V& b)const{
    V v{};
    for(int i=0;i<12;i++)if(a[i])
      for(int j=0;j<12;j++)if(b[j])axpy(v,T[i][j],a[i]*b[j]);
    return v;
  }
  Mat left(const V& a)const{
    Mat z{};
    for(int i=0;i<12;i++)if(a[i])for(int j=0;j<12;j++)axpy(z[j],T[i][j],a[i]);
    return z;
  }
};
V mv(const Mat& T,const V& a){ V z{};for(int i=0;i<12;i++)if(a[i])axpy(z,T[i],a[i]);return z; }
V read(){V x;for(auto& z:x)std::cin>>z;assert(std::cin);return x;}
bool invertible_mod(const Mat& M,int p){
  int T[12][12];
  for(int i=0;i<12;i++)for(int j=0;j<12;j++)T[i][j]=mpz_fdiv_ui(M[i][j].get_mpz_t(),p);
  auto inv=[&](int a){for(int j=1;j<p;j++)if(a*j%p==1)return j;return 0;};
  for(int i=0;i<12;i++){
    int j=i;while(j<12&&!T[j][i])++j;
    if(j==12)return false;
    for(int k=0;k<12;k++)std::swap(T[i][k],T[j][k]);
    int m=inv(T[i][i]);assert(m);
    for(int j=i+1;j<12;j++){
      int u=(m*T[j][i])%p;
      if(u)for(int k=i;k<12;k++)T[j][k]=(T[j][k]+p*p-u*T[i][k])%p;
    }
  }
  return true;
}
int main(){
  Z D;std::cin>>D;
  Ring R;R.init();
  std::array<std::vector<std::pair<int,Mat>>,15>A;
  Row csum{};
  for(int i=0;i<15;i++)for(int j=0;j<15;j++){
    V x=read();
    csum[i]=sum(csum[i],x);
    if(j>=i)assert(!nz(x));
    if(nz(x))A[i].push_back({j,R.left(x)});
  }
  std::array<Mat,15>b;
  for(auto& x:b)x=R.left(read());
  for(const auto& x:csum)assert(read()==x);
  const V target=read();
  std::vector<Z> power{1};for(int i=0;i<11;i++)power.push_back(D*power.back());
  auto weight=[&](const Row& u){
    V z{};
    for(int i=0;i<15;i++)z=sum(z,mv(b[i],u[i]));
    return z;
  };
  std::cout<<"strict tableau and actual clocks; common scale decimal digits "<<D.get_str().size()<<std::endl;
  struct Node{int n;Z gamma;Row phi;int action=-1;};
  std::vector<Node> t;t.reserve(1205);
  std::vector<Row> actions;actions.reserve(500);
  Row leaf;leaf.fill(one());t.push_back({1,1,leaf});
  auto child=[&](int i)->const Row&{
    auto& q=t[i];
    if(q.action<0){
      Row a{};
      for(int j=0;j<15;j++)for(const auto& [k,M]:A[j])a[j]=sum(a[j],mv(M,q.phi[k]));
      q.action=actions.size();actions.push_back(std::move(a));
    }
    return actions[q.action];
  };
  auto check=[&](const Node& q){
    auto v=weight(q.phi);
    assert(v[0]*q.gamma==power[q.n]);
    for(int i=1;i<12;i++)assert(!v[i]);
  };
  check(t.front());
  int count=1;
  for(int n=2;n<=10;n++){
    int start=t.size();int current=0;std::vector<int> buf;
    std::function<void(int,int)> gen;
    gen=[&](int rem,int from){
      if(!rem){
        Node q{n,n,child(buf[0])};q.gamma*=t[buf[0]].gamma;
        for(size_t i=1;i<buf.size();i++){
          int k=buf[i];q.gamma*=t[k].gamma;
          auto& a=child(k);
          for(int j=0;j<15;j++)q.phi[j]=R.mul(q.phi[j],a[j]);
        }
        check(q);current++;count++;
        if(n<10)t.push_back(std::move(q));
        return;
      }
      for(int i=from;i<start&&t[i].n<=rem;i++){
        buf.push_back(i);gen(rem-t[i].n,i);buf.pop_back();
      }
    };
    gen(n-1,0);
    std::cout<<"order "<<n<<" ordinary rooted count "<<current<<std::endl;
  }
  assert(t.size()==486&&count==1205);
  Row q=leaf;const Row& u=child(0);
  for(int j=0;j<10;j++)for(int i=0;i<15;i++)q[i]=R.mul(q[i],u[i]);
  V x=weight(q);
  for(auto& z:x)z*=11;
  x[0]-=power[11];
  assert(x==target&&nz(x));
  int cert=0;
  for(int p:{101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,
        179,181,191,193,197,199,211,223,227,229,233,239,241,251,257})
    if(invertible_mod(R.left(x),p)){cert=p;break;}
  assert(cert);
  std::cout<<"all 1,205 exact order-through-ten conditions; unit bush determinant detected mod "<<cert<<std::endl;
}
