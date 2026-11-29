// Independent integer replay by adding a leaf at every tree vertex.
// Input: stage count, stage denominator D, weight denominator E, then
// the 8 signed integer tower coordinates of each scaled entry.
#include <gmpxx.h>
#include <array>
#include <vector>
#include <set>
#include <map>
#include <fstream>
#include <iostream>
#include <cassert>
#include <algorithm>
using std::vector; using Z=mpz_class;
using Q2=std::array<Z,2>;
using Q4=std::array<Z,4>;
using Q8=std::array<Z,8>;
template<class V> V add(V x,const V &y){for(size_t i=0;i<x.size();i++)x[i]+=y[i];return x;}
template<class V> V sub(V x,const V &y){for(size_t i=0;i<x.size();i++)x[i]-=y[i];return x;}
template<class V> V sc(V x,const Z &c){for(Z &u:x)u*=c;return x;}
Q2 prod2(const Q2 &x,const Q2 &y){
    Z a=x[0]*y[0],b=x[1]*y[1],c=(x[0]+x[1])*(y[0]+y[1]);
    return {a+15*b,c-a-b};
}
Q4 prod4(const Q4 &x,const Q4 &y){
    Q2 u{x[0],x[1]},v{x[2],x[3]},w{y[0],y[1]},z{y[2],y[3]};
    Q2 a=prod2(u,w),b=prod2(v,z),c=sub(sub(prod2(add(u,v),add(w,z)),a),b);
    return {a[0]+495*b[0]-990*b[1],a[1]+495*b[1]-66*b[0],c[0],c[1]};
}
bool zer8(const Q8 &r){return std::all_of(r.begin(),r.end(),[](const Z &v){return v==0;});}
bool constant8(const Q8 &r){return std::all_of(r.begin()+1,r.end(),[](const Z &v){return v==0;});}
Q8 prod8(const Q8 &x,const Q8 &y){
    if(constant8(x))return sc(y,x[0]);
    if(constant8(y))return sc(x,y[0]);
    Q4 u{x[0],x[1],x[2],x[3]},v{x[4],x[5],x[6],x[7]},
       w{y[0],y[1],y[2],y[3]},z{y[4],y[5],y[6],y[7]};
    Q4 a=prod4(u,w),b=prod4(v,z),c=sub(sub(prod4(add(u,v),add(w,z)),a),b);
    return {a[0]+495*b[0]+990*b[1],a[1]+495*b[1]+66*b[0],
            a[2]+495*b[2]+990*b[3],a[3]+495*b[3]+66*b[2],c[0],c[1],c[2],c[3]};
}
int main(int argc,char **argv){
    if(argc!=2)return 2;
    std::ifstream is(argv[1]); int s; Z D,E;
    is>>s>>D>>E; if(!is || s<=0 || D<=0 || E<=0)return 3;
    vector<vector<Q8>> A(s);vector<Q8> b(s);
    for(int i=0;i<s;i++){A[i].resize(i);for(auto &x:A[i])for(Z &q:x)is>>q;}
    for(auto &x:b)for(Z &q:x)is>>q;
    if(!is)return 4;
    Q8 one{};one[0]=1;
    vector<vector<int>> ts(1);
    std::map<vector<int>,int> tab{{{},0}};
    vector<vector<vector<int>>> growth;
    vector<unsigned long> fct;
    vector<vector<Q8>> incoming;
    vector<Z> den(13);den[0]=E;for(int n=1;n<13;n++)den[n]=den[n-1]*D;
    int old=0;size_t verified=0;
    const int counts[]={1,1,2,4,9,20,48,115,286,719,1842,4766};
    for(int n=1;n<=12;n++){
        int len=ts.size();
        assert(len-old==counts[n-1]);
        std::set<vector<int>> step;
        for(int t=old;t<len;t++){
            unsigned long fac=n;vector<Q8> phi(s,one);
            for(int u:ts[t]){
                fac*=fct[u];
                for(int i=0;i<s;i++)phi[i]=prod8(phi[i],incoming[u][i]);
            }
            fct.push_back(fac);
            Q8 val{};
            for(int i=0;i<s;i++)if(!zer8(b[i]))val=add(val,prod8(b[i],phi[i]));
            val=sc(val,Z(fac));
            val[0]-=den[n-1];
            if(!zer8(val)){std::cerr<<"Failed order gate "<<n<<" tree "<<t<<" factorial "<<fac<<std::endl;return 1;}
            verified++;
            vector<Q8> act(s);
            if(n<12)for(int i=0;i<s;i++)for(int j=0;j<i;j++)
                if(!zer8(A[i][j])&&!zer8(phi[j]))act[i]=add(act[i],prod8(A[i][j],phi[j]));
            incoming.push_back(std::move(act));
            if(n==12)continue;
            std::set<vector<int>> next;
            vector<int> root=ts[t];root.insert(root.begin(),0);next.insert(root);
            for(size_t k=0;k<ts[t].size();k++){
                int u=ts[t][k];
                for(const auto &gu:growth[u]){
                    auto gx=ts[t];gx[k]=tab.at(gu);std::sort(gx.begin(),gx.end());next.insert(gx);
                }
            }
            growth.emplace_back(next.begin(),next.end());step.insert(next.begin(),next.end());
        }
        old=len;
        if(n<12)for(const auto &u:step){tab.emplace(u,ts.size());ts.push_back(u);}
        std::cout<<"Size "<<n<<": "<<counts[n-1]<<" exact rooted gates checked"<<std::endl;
    }
    assert(verified==7813);
    Q8 val{};
    for(int i=0;i<s;i++)if(!zer8(b[i])){
        Q8 c{};for(const auto &x:A[i])c=add(c,x);
        Q8 e=one;for(int k=0;k<12;k++)e=prod8(e,c);
        val=add(val,prod8(b[i],e));
    }
    val=sc(val,Z(13));val[0]-=den[12];assert(!zer8(val));assert(constant8(val));
    mpq_class defect(val[0],den[12]);defect.canonicalize();
    std::cout<<s<<" genuine strictly explicit physical rows; all "<<verified<<" orders; exact normalized size-13 bush failure "<<defect<<std::endl;
}
