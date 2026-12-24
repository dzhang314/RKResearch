#include <algorithm>
#include <array>
#include <iostream>
using namespace std;
// Necessary sign screen only, all eleven labels strictly distinct.
// No characteristic-zero exclusion or test of tied roots.
// 0=literal0,1=literal1,2=a,3=t,4=x,5=y,6=b,7=d,8,9,10=split.
int main(){
 array<int,11> p{0,1,2,3,4,5,6,7,8,9,10}; long long n=0,nc=0,np=0,allclock=0,allroot=0,c2=0,c3=0,c4=0; int rank[11];
 do{
 for(int i=0;i<11;i++)rank[p[i]]=i;
 if(rank[0]>rank[1]||rank[8]>rank[9]||rank[9]>rank[10])continue;
 n++;
 auto sg=[&](int a,int b){return rank[a]>rank[b]?1:-1;};
 auto S=[&](int z){return sg(z,8)*sg(z,9)*sg(z,10);};
 auto U=[&](int z){return sg(z,0)*sg(z,2)*sg(z,6);};
 auto V=[&](int z){return sg(z,1)*sg(z,3)*sg(z,7);};
 int l=sg(0,2)*sg(0,4)*sg(0,6)*S(0);
 if(l!=sg(2,0)*sg(2,4)*sg(2,6)*S(2)||l!=sg(6,0)*sg(6,2)*sg(6,4)*S(6))continue;
 int r=sg(1,3)*sg(1,5)*sg(1,7)*S(1);
 if(r!=sg(3,1)*sg(3,5)*sg(3,7)*S(3)||r!=sg(7,1)*sg(7,3)*sg(7,5)*S(7))continue;
 int l1=l*S(4)*U(4),r1=r*S(5)*V(5); // sign(1-u), sign(1-v)
 if((l==-1&&l1==1)||(r==-1&&r1==1))continue; // impossible u>6 and u<1
 nc++;
 int cc[7]={2,3,4,5,8,9,10};sort(cc,cc+7,[&](int a,int b){return rank[a]<rank[b];});
 bool ok=false;
 for(int ex=-1;ex<7;ex++)for(int orient:{-1,1}){
  int ds[11]={};ds[0]=ds[1]=1; bool good=true;
  for(int j=0;j<7;j++){int z=cc[j];ds[z]=orient*(j%2?-1:1)*(j==ex?-1:1);if((rank[z]<rank[0]||rank[z]>rank[1])&&ds[z]<0)good=false;}
  if(!good)continue;
  int cuts=0,last=1;for(int z:cc)if(rank[0]<rank[z]&&rank[z]<rank[1]){cuts+=ds[z]!=last;last=ds[z];}cuts+=last!=1;if(cuts>6)continue;
  // modified weights all positive except ex; determine sign of active sums via monic hull.
  // omega = -xi/(D6*T'), hence orientation = -sign(xi).
  int xi=-orient;int neg=0;for(int z:{0,1,2,3,4,5,8,9,10}){
   int pr=1;for(int w:{0,1,2,3,4,5,8,9,10})if(w!=z)pr*=sg(z,w);
   neg+=(xi*ds[z]*pr<0);
  }
  if(neg!=(xi<0?2:1))continue;
  int th=U(8)*V(8)*ds[8];
  if(th!=U(9)*V(9)*ds[9]||th!=U(10)*V(10)*ds[10])continue;
  int us=U(4)*V(4)*ds[4]*th,vs=U(5)*V(5)*ds[5]*th;
  // for u>1, u positive; if 6-u<0, both u positive and 1-u negative.
  if((l1<0&&us<0)||(r1<0&&vs<0))continue;
  // if u<0 then 1-u>0 6-u>0, already checked.
  ok=true;
 }
 if(ok){
 int interior=0;for(int z:{4,5,6,7})interior+=(rank[0]<rank[z]&&rank[z]<rank[1]);
 if(interior<2)continue;
 if(interior==2){
   // FK=W*Q with sign-definite W and Q the orthogonal quadratic.
   // I_r has fixed sign for exterior roots; no two exterior roots
   // on either same side in one primitive.
   auto bad=[&](initializer_list<int> l){int lo=0,hi=0;for(int z:l){lo+=rank[z]<=rank[0];hi+=rank[z]>=rank[1];}return lo>1||hi>1;};
   if(bad({0,2,4,6})||bad({1,3,5,7}))continue;
 }
 np++;c2+=interior==2;c3+=interior==3;c4+=interior==4;
 bool cl=true;for(int z:cc)cl&=rank[0]<rank[z]&&rank[z]<rank[1];allclock+=cl;allroot+=cl&&interior==4;
 }
 }while(next_permutation(p.begin(),p.end()));
 cout<<"orders "<<n<<" cubic-sign "<<nc<<" remaining "<<np<<" all-proper-clocks-interior "<<allclock<<" all-roots-interior "<<allroot<<" two/three/four simple sign changes "<<c2<<" "<<c3<<" "<<c4<<"\n";
}
