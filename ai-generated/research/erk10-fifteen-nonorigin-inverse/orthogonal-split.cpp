#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
int m,p,n=5; using V = array<int,6>; vector<array<int,2>> pairs; vector<int> indices; unsigned long long count=0,sol=0; int report=0;
int red(long long x){return (x%m+m)%m;}
bool gate(V const& a){
 return !red(35*a[0]+7*a[2]+3*a[4]) && !red(21*a[1]+9*a[3]+5*a[5]) && !red(21*a[0]+9*a[2]+5*a[4]) && !red(a[2]+14*a[0]) && !red(a[4]-21*a[0]);
}
void run(V const&a,int j,int start){
 if(j==n){
  ++count;
  if(gate(a)){
   ++sol;
   if(report-- >0){
    for(auto i:indices)cout<<"("<<pairs[i][0]<<","<<pairs[i][1]<<") ";
    cout<<" -> "; for(auto x:a)cout<<x<<" ";cout<<"\n";
   }
  }
  return;
 }
 for(int i=start;i<(int)pairs.size();i++){
  auto [u,v]=pairs[i];V b{};
  for(int k=0;k<=j;k++){
   b[k]=red(b[k]-u*a[k]);b[k+1]=red(b[k+1]+v*a[k]);
  }
  indices.push_back(i);run(b,j+1,i);indices.pop_back();
 }
}
int main(int argc,char**argv){assert(argc>=3);p=atoi(argv[1]);m=atoi(argv[2]);if(argc>3)report=atoi(argv[3]);
 for(int i=0;i<m;i++)pairs.push_back({i,1});
 for(int i=0;i<m;i+=p)pairs.push_back({1,i});
 run({1,0,0,0,0,0},0,0);
 cout<<"prime "<<p<<" modulus "<<m<<" classes "<<pairs.size()<<" tests "<<count<<" survivors "<<sol<<"\n";
}
