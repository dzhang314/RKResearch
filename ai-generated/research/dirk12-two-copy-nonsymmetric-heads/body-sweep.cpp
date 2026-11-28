#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
using Q=mpq_class;
const int S[]={2,3,5,7,11};
const int primes[]={17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
const int np=sizeof(primes)/sizeof(*primes);
const int body[2][6]={{3,4,5,7,9,12},{3,5,7,8,10,11}};
using Poly=vector<Q>;
Poly mul(const Poly&a,const Poly&b){
  Poly c(a.size()+b.size()-1);
  for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++) c[i+j]+=a[i]*b[j];
  return c;
}
Poly poly(const vector<Q>&r){
  Poly c={1}; for(Q x:r)c=mul(c,{-x,1}); return c;
}
Q integ(const Poly&a,int k=0){
  Q q;
  for(size_t i=0;i<a.size();i++){long j=i+k;q+=a[i]*Q(6,(j+2)*(j+3)*(j+4)*(j+5));}
  q.canonicalize();return q;
}
bool paid(Z d){
  for(int p:S)while(mpz_divisible_ui_p(d.get_mpz_t(),p)) d/=p;
  return d==1;
}
int mod(long a,int p){int r=a%p;return r<0?r+p:r;}
int inv(int a,int p){a=mod(a,p);for(int i=1;i<p;i++)if(a*i%p==1)return i;abort();}
bool square[100][100]={};
struct Gate{int p, weights[8];uint64_t counts[4]={};};
vector<Gate> gs;
uint64_t hit=0, sqrts=0, finish=0;
set<vector<Q>> done;
bool pass4(const int*m,const Gate&g){
  int p=g.p, A=mod(m[0],p),B=mod(m[1],p),C=mod(m[2],p),D=mod(m[3],p);
  int r0=mod(A*B*C*D,p),r1=mod(-(A*B*(C+D)+C*D*(A+B)),p),r2=mod(A*B+C*D+(A+B)*(C+D),p),r3=mod(-A-B-C-D,p);
  const int*w=g.weights; int q[4];
  for(int i=0;i<4;i++)q[i]=(r0*w[i]+r1*w[i+1]+r2*w[i+2]+r3*w[i+3]+w[i+4])%p;
  int h=mod(q[0]*q[2]-q[1]*q[1],p),n=mod(q[0]*q[3]-q[1]*q[2],p),t=mod(q[1]*q[3]-q[2]*q[2],p);
  if(!h)return !n&&!t&&((q[0]||q[1]||q[2])||!q[3]);
  return square[p][mod(n*n-4*t*h,p)];
}
bool candidate4(int D,const int*m){
  hit++;
  for(const Gate&g:gs)if(!pass4(m,g))return false;
  sqrts++;
  vector<Q> A;
  for(int i=0;i<4;i++){Q t(m[i],D);t.canonicalize();A.push_back(t);}
  Poly P=poly(A);
  Q q0=integ(P,0),q1=integ(P,1),q2=integ(P,2),q3=integ(P,3);
  Q H=q0*q2-q1*q1;
  if(!H)return false;
  Q n=(q0*q3-q1*q2)/H,t=(q1*q3-q2*q2)/H;
  if(!paid(n.get_den())||!paid(t.get_den()))return false;
  Q disc=n*n-4*t;Z a=disc.get_num(),b=disc.get_den();
  if(a<=0||!mpz_perfect_square_p(a.get_mpz_t())||!mpz_perfect_square_p(b.get_mpz_t()))return false;
  mpz_sqrt(a.get_mpz_t(),a.get_mpz_t());mpz_sqrt(b.get_mpz_t(),b.get_mpz_t());
  Q r(a,b);A.push_back((n+r)/2);A.push_back((n-r)/2);
  sort(A.begin(),A.end());
  if(!done.insert(A).second||adjacent_find(A.begin(),A.end())!=A.end()||count(A.begin(),A.end(),0)||count(A.begin(),A.end(),1))return false;
  if(!all_of(A.begin(),A.end(),[](Q q){return paid(q.get_den());}))return false;
  finish++;
  vector<Q> d;
  for(int i=0;i<6;i++){auto C=A;C.erase(C.begin()+i);auto P=poly(C);Q q=integ(P);for(Q x:C)q/=A[i]-x;q/=(-6*A[i]);d.push_back(q);}
  bool ok=all_of(d.begin(),d.end(),[](Q q){return paid(q.get_den());});
  cout<<(ok?"PAID":"UNPAID");
  for(Q a:A)cout<<" "<<a;
  cout<<" /";for(Q a:d)cout<<" "<<a;cout<<endl;
  return ok;
}
void config(int D){
  gs.clear();
  for(int pr:primes){
    Gate f; f.p=pr;int t=1;
    for(int i=0;i<8;i++){
      f.weights[i]=mod((long)t*6*inv((i+2)*(i+3)*(i+4)*(i+5),pr),pr);
      t=t*D%pr;
    }
    gs.push_back(f);
  }
}
void spans(int D,int lo,int hi){
  config(D);array<vector<int>,13> by;
  for(int i=lo;i<=hi;i++)if(i&&i!=D)by[mod(i*inv(D,13),13)].push_back(i);
  int m[4];
  for(int j=0;j<2;j++)
    for(int a=0;a<3;a++)for(int b=a+1;b<4;b++)for(int c=b+1;c<5;c++)for(int d=c+1;d<6;d++)
      for(int aa:by[body[j][a]])for(int bb:by[body[j][b]])for(int cc:by[body[j][c]])for(int dd:by[body[j][d]]){
        if(gcd(gcd(gcd(gcd(D,aa),bb),cc),dd)>1)continue;
        m[0]=aa;m[1]=bb;m[2]=cc;m[3]=dd;
        candidate4(D,m);
      }
}
int main(int argc,char**argv){
  if(argc<4){cerr<<"usage: body-sweep min-den max-den integer-radius\n";return 1;}
  for(int p:primes)for(int i=0;i<p;i++)square[p][i*i%p]=true;
  int k=atoi(argv[3]);
  for(int i=atoi(argv[1]);i<=atoi(argv[2]);i++){
    if(!paid(Z(i)))continue;
    spans(i,-(k-1)*i,k*i);
    cerr<<"d "<<i<<" mod13 four-anchor trials "<<hit<<" other modular gates "<<sqrts<<" exact rational roots "<<finish<<"\n";
  }
}
