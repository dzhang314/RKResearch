// Grade bases in the literal degree-12 integer-polynomial tower.
#define main q3_all_rooted_main_not_called
#include "verify-q3.cpp"
#undef main

using QQ=mpq_class;
Ring K;
Z gcd(const Z& a,const Z& b){ Z c;mpz_gcd(c.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return c;}
Z lcm(const Z& a,const Z& b){ Z c;mpz_lcm(c.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return c;}
struct E{
  V n{};
  Z d=1;
  E()=default;
  E(long k){n[0]=k;}
  E(V p,Z q):n(std::move(p)),d(std::move(q)){
    assert(d);
    if(d<0){d=-d;for(auto& a:n)a=-a;}
    Z g=d;
    for(const auto& a:n)if(a&&g!=1)g=gcd(g,a);
    if(g!=1){for(auto& a:n)if(a)mpz_divexact(a.get_mpz_t(),a.get_mpz_t(),g.get_mpz_t());mpz_divexact(d.get_mpz_t(),d.get_mpz_t(),g.get_mpz_t());}
  }
  explicit operator bool()const{return nz(n);}
  friend bool operator==(const E& a,const E& b){ return a.d==b.d&&a.n==b.n; }
  friend E operator+(const E& a,const E& b){
    if(!a)return b;if(!b)return a;
    Z g=gcd(a.d,b.d),u=a.d/g,v=b.d/g;
    V p{}; axpy(p,a.n,v);axpy(p,b.n,u);
    return E(std::move(p),a.d*v);
  }
  friend E operator-(const E& a,const E& b){
    if(!b)return a;
    Z g=gcd(a.d,b.d),u=a.d/g,v=b.d/g;
    V p{};axpy(p,a.n,v);axpy(p,b.n,u,true);
    return E(std::move(p),a.d*v);
  }
  friend E operator*(const E& a,const E& b){
    if(!a||!b)return 0;
    if(a==1)return b;if(b==1)return a;
    return E(K.mul(a.n,b.n),a.d*b.d);
  }
  E inverse()const{
    assert(*this);
    if(std::count_if(n.begin()+1,n.end(),[](const auto& x){return x!=0;})==0){
      auto p=one();p[0]=d;return E(std::move(p),n[0]);
    }
    auto m=K.left(n);
    // Fraction-free Bareiss on the integer matrix for multiplication by n.
    Z T[12][13];
    for(int i=0;i<12;i++)for(int j=0;j<12;j++)T[i][j]=m[j][i];
    T[0][12]=d;Z prev=1;
    for(int i=0;i<12;i++){
      int p=i;while(p<12&&!T[p][i])p++;
      assert(p<12);
      if(p!=i)for(int j=i;j<=12;j++)std::swap(T[p][j],T[i][j]);
      for(int j=i+1;j<12;j++){
        for(int k=i+1;k<=12;k++){
          Z a=T[j][k]*T[i][i]-T[j][i]*T[i][k];
          assert(mpz_divisible_p(a.get_mpz_t(),prev.get_mpz_t()));
          mpz_divexact(T[j][k].get_mpz_t(),a.get_mpz_t(),prev.get_mpz_t());
        }
        T[j][i]=0;
      }
      prev=T[i][i];
    }
    QQ x[12];
    for(int i=11;i>=0;i--){
      x[i]=T[i][12];
      for(int j=i+1;j<12;j++)x[i]-=QQ(T[i][j])*x[j];
      x[i]/=QQ(T[i][i]);
    }
    Z D=1;for(int i=0;i<12;i++)D=lcm(D,x[i].get_den());
    V p{};for(int i=0;i<12;i++)p[i]=x[i].get_num()*(D/x[i].get_den());
    auto e=E(std::move(p),D);assert(*this*e==1);return e;
  }
};
using W=std::array<E,15>;
using Flag=std::vector<W>;
W mul(const W& x,const W& y){W z;for(int i=0;i<15;i++)z[i]=x[i]*y[i];return z;}
W sc(const E& k,const W& x){W z;for(int i=0;i<15;i++)z[i]=k*x[i];return z;}
W sub(const W& x,const W& y){W z;for(int i=0;i<15;i++)z[i]=x[i]-y[i];return z;}
bool zero(const W& x){return std::none_of(x.begin(),x.end(),[](auto& z){return (bool)z;});}
void line(const E& x){std::cout<<x.d;for(auto& z:x.n)std::cout<<" "<<z;std::cout<<"\n";}
int main(){
  Z D;std::cin>>D;K.init();
  std::array<W,15>A;
  for(int i=0;i<15;i++)for(int j=0;j<15;j++){
    A[i][j]=E(read(),D);if(j>=i)assert(!A[i][j]);
  }
  W b,c;for(auto& x:b)x=E(read(),D);for(auto& x:c)x=E(read(),D);
  auto expectedBush=read();
  Z D11;mpz_pow_ui(D11.get_mpz_t(),D.get_mpz_t(),11);
  auto at=[&](const W& v){W z;for(int i=0;i<15;i++)for(int j=0;j<i;j++)z[i]=z[i]+A[i][j]*v[j];return z;};
  auto out=[&](const W& v){E z;for(int j=0;j<15;j++)z=z+b[j]*v[j];return z;};
  std::array<W,11> powers;
  powers[0].fill(1);
  assert(at(powers[0])==c);
  for(int i=1;i<=10;i++)powers[i]=mul(powers[i-1],c);
  Flag B[10];
  int ranks[10]={0,0,1,2,4,6,8,10,12,13};
  std::vector<int> dense;
  for(int d=1;d<=9;d++){
    auto &BB=B[d];auto pop=[&](W z){
      for(int j=0;j<(int)BB.size();j++)if(z[j+1])z=sub(z,sc(z[j+1],BB[j]));
      if(zero(z))return;
      assert(BB.size()<(size_t)ranks[d]);
      int i=BB.size()+1;
      for(int j=0;j<i;j++)assert(!z[j]);
      assert(z[i]);auto iv=z[i].inverse();
      z=sc(iv,z);assert(z[i]==1);
      for(auto& w:BB)if(w[i])w=sub(w,sc(w[i],z));
      BB.push_back(z);
    };
    pop(sub(sc(d,at(powers[d-1])),powers[d]));
    assert(d==1||(int)BB.size()==1);
    if(d==3){pop(at(B[2][0]));}
    else if(d>=4)for(int i=0;(int)BB.size()<ranks[d];i++){
      assert(i<(int)B[d-1].size());
      pop(at(B[d-1][i]));
      if((int)BB.size()<ranks[d])pop(mul(c,B[d-1][i]));
    }
    assert((int)BB.size()==ranks[d]);
    for(int i=0;i<ranks[d];i++){
      for(int j=0;j<=ranks[d];j++)assert(BB[i][j]==E(j==i+1));
      assert(!out(BB[i]));
    }
    std::cerr<<"grade "<<d<<" exact rank "<<BB.size()<<" pivots 1.."<<BB.size()<<std::endl;
    for(const auto& w:BB)for(const auto& z:w)line(z);
  }
  auto mem=[&](int d,W z){
    for(int i=0;i<ranks[d];i++)if(z[i+1])z=sub(z,sc(z[i+1],B[d][i]));
    assert(zero(z));
  };
  for(int d=0;d<10;d++){
    assert(E(d+1)*out(powers[d])==1);
    if(d<9){
      mem(d+1,sub(sc(d+1,at(powers[d])),powers[d+1]));
      for(const auto& z:B[d]){mem(d+1,at(z));mem(d+1,mul(c,z));}
    }
    for(int e=d;d+e<10;e++)for(int i=0;i<ranks[d];i++)
      for(int j=(d==e?i:0);j<ranks[e];j++)mem(d+e,mul(B[d][i],B[e][j]));
    std::cerr<<"grade "<<d<<" exact all A/C/primitive/product/silent/scalar identities"<<std::endl;
  }
  E defect=E(11)*out(powers[10])-1;
  assert(defect&&defect==E(expectedBush,D11));
  line(defect);line(defect.inverse());
  std::cerr<<"strict tableau, all homogeneous closure data and unit order-eleven bush verified\n";
}
