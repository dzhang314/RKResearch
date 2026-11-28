// Independent exact integer sieve for all possible 12-site scalar front clocks.
// Usage: c++ -std=c++17 -O3 sieve.cpp -o sieve && ./sieve
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using std::array; using std::vector;
using I = long long;
static constexpr I height = 173028;
static constexpr I bound = 532*height*height;
static constexpr array<int,5> primes{2,3,5,7,11};
static constexpr array<int,9> base36{0,36,4,6,9,18,24,30,54};
static constexpr array<int,3> residues{4,6,9};
static I unpaid(I a) {
  a=std::llabs(a);
  if (!a) return 0;
  for (auto p:primes) while (a%p==0) a/=p;
  return a;
}
struct Point { I n,d,u; };
static void build(I a, int k, vector<I>& ds) {
  if (k==5) { ds.push_back(a); return; }
  for (; a<=height; a*=primes[k]) build(a,k+1,ds);
}
static I gap(const Point &a,const Point &b) {
  return unpaid(a.n*b.d-b.n*a.d);
}
static I E(const Point &a,const Point &b) {
  return unpaid(134*a.d*b.d-133*(a.n*b.d+b.n*a.d)+132*a.n*b.n);
}
static bool pay(I n, std::initializer_list<I> factors) {
  if (!n) return false;
  for (I z:factors) { if (!z || n%z) return false; n/=z; }
  return true;
}
int main() {
  vector<I> ds; build(1,0,ds);
  array<vector<Point>,3> v;
  for (const I d:ds) for (int k=0;k<3;++k) {
    const I r=residues[k]*d%13;
    for (I n=r-13*((height+r)/13); n<=height; n+=13) {
      if (std::gcd(n,d)!=1) continue;
      I u=1; bool ok=true;
      for (I t:base36) {
        const I z=unpaid(36*n-t*d);
        if (!z || u>bound/z) {ok=false;break;}
        u*=z;
      }
      if (ok) v[k].push_back({n,d,u});
    }
  }
  for (auto& a:v) {
    std::sort(a.begin(),a.end(),[](auto& b,auto& c){return b.u<c.u;});
    std::cout << "pool " << a.size() << "\n";
  }
  int cnt=0;
  for (const auto& b:v[1]) for (const auto& c:v[2]) {
    const I bc=gap(b,c), ea=E(b,c);
    if (!pay(ea,{bc}) || std::gcd(b.u,c.u)>1 || std::gcd(bc,b.u)>1
        || std::gcd(bc,c.u)>1) continue;
    for (const auto& a:v[0]) {
      if (a.u>ea) break;
      if (!pay(ea,{a.u}) || std::gcd(a.u,b.u)>1 ||
          std::gcd(a.u,c.u)>1 || std::gcd(a.u,bc)>1) continue;
      const I ab=gap(a,b), ac=gap(a,c);
      const array<I,6> us{a.u,b.u,c.u,ab,ac,bc};
      bool ok=true;
      for (int i=0;i<6;++i) for (int j=i+1;j<6;++j)
        if (std::gcd(us[i],us[j])!=1) ok=false;
      if (!ok || !pay(ea,{a.u,ab,ac}) ||
          !pay(E(a,c),{b.u,ab,bc}) || !pay(E(a,b),{c.u,ac,bc})) continue;
      ++cnt;
      std::cout << a.n << "/" << a.d << " " << b.n << "/" << b.d
                << " " << c.n << "/" << c.d << "\n";
    }
  }
  std::cout << "count " << cnt << "\n";
  return cnt!=3;
}
