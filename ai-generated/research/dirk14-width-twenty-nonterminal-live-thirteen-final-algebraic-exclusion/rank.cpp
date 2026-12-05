// Deterministic degree-60 homogeneous Macaulay row rank over F_101.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int P=101, N=60, D=30;
struct Term{int a,b,v;};
int main(int argc,char**argv){
    assert(argc==3);
    string mode=argv[2];
    assert(mode=="standard" || mode=="direct");
    ifstream in(argv[1]);
    int m; in>>m; assert(in && m==20);
    vector<vector<Term>> polys(m);
    for(auto& f:polys){
        int k; in>>k; assert(in && k>0); f.resize(k);
        for(auto& t:f){
            in>>t.a>>t.b>>t.v;
            assert(in && t.a>=0 && t.b>=0 && t.a+t.b<=D && t.v>0 && t.v<P);
        }
    }
    constexpr int n=(N+1)*(N+2)/2;
    vector<vector<int>> idx(N+1,vector<int>(N+1,-1));
    int count_cols=0;
    for(int d=N;d>=0;--d)
        for(int a=d;a>=0;--a) idx[a][d-a]=count_cols++;
    assert(count_cols==n);
    vector<vector<uint8_t>> piv(n);
    vector<uint8_t> row(n);
    array<int,P> inv{};
    for(int j=1;j<P;++j)
        for(int k=1;k<P;++k) if(j*k%P==1){inv[j]=k; break;}
    uint8_t mul[P][P];
    for(int i=0;i<P;++i) for(int j=0;j<P;++j) mul[i][j]=i*j%P;
    for(int i=1;i<P;++i) assert(inv[i]&&i*inv[i]%P==1);
    // Reversal of the generator order gives a second independent elimination.
    if(mode=="direct") reverse(polys.begin(),polys.end());
    int rank=0,count=0;
    for(int d=N-D;d>=0;--d)
        for(int a=d;a>=0;--a)
            for(auto&f:polys){
                int b=d-a;
                fill(row.begin(),row.end(),0);
                for(auto t:f) row[idx[t.a+a][t.b+b]]=t.v;
                for(int j=0;j<n;++j){
                    int q=row[j];
                    if(!q) continue;
                    if(piv[j].empty()){
                        auto k=mul[inv[q]];
                        for(int l=j;l<n;++l) row[l]=k[row[l]];
                        assert(row[j]==1);
                        piv[j]=row;++rank;break;
                    }
                    auto k=mul[q];auto ps=piv[j].data();auto rs=row.data();
                    for(int l=j;l<n;++l){
                        int z=rs[l]-k[ps[l]];
                        rs[l]=z+(z<0)*P;
                    }
                }
                ++count;
            }
    assert(count==9920 && n==1891 && rank==1654 && n-rank==237);
    cout<<"Homogeneous Macaulay degree "<<N<<": "<<count<<" rows, "<<n
        <<" columns, rank mod "<<P<<" = "<<rank<<", cokernel "<<n-rank<<"\n";
}
