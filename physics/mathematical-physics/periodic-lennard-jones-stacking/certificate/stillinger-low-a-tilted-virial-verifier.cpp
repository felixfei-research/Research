
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <tuple>
#include <vector>
using I64 = int64_t; using I128 = __int128_t;
using namespace std;
const I64 S=1000000000000LL;
I64 as64(I128 x){assert(x>=numeric_limits<I64>::min()&&x<=numeric_limits<I64>::max());return (I64)x;}
I64 floorD(I128 x,I128 y){assert(y>0);return as64(x/y-((x%y)<0));}
I64 ceilD(I128 x,I128 y){return -floorD(-x,y);}
struct R{
 I64 lo,hi;
 R(I64 a=0,I64 b=0):lo(a),hi(b){assert(a<=b);}
 static R p(I64 a){return R(a,a);}
};
R operator+(R a,R b){return R(as64(I128(a.lo)+b.lo),as64(I128(a.hi)+b.hi));}
R operator-(R a,R b){return R(as64(I128(a.lo)-b.hi),as64(I128(a.hi)-b.lo));}
R operator*(R a,R b){
 array<I128,4> v{I128(a.lo)*b.lo,I128(a.lo)*b.hi,I128(a.hi)*b.lo,I128(a.hi)*b.hi};
 return R(floorD(*min_element(v.begin(),v.end()),S),ceilD(*max_element(v.begin(),v.end()),S));
}
R times(R a,I64 c){return c>=0?R(as64(I128(a.lo)*c),as64(I128(a.hi)*c)):R(as64(I128(a.hi)*c),as64(I128(a.lo)*c));}
R over(R a,I64 c){return R(floorD(a.lo,c),ceilD(a.hi,c));}
R inv(R a){assert(a.lo>0);return R(floorD(I128(S)*S,a.hi),ceilD(I128(S)*S,a.lo));}
R sq(R a){
 I128 x=I128(a.lo)*a.lo,y=I128(a.hi)*a.hi;
 return R((a.lo<=0&&a.hi>=0)?0:floorD(min(x,y),S),ceilD(max(x,y),S));
}

const I64 HLO=550000000000LL, HHI=700000000000LL;
const I64 AMIN=718000000000LL, AMAX=845000000000LL;
const I64 FORCE_ROW=525*S, TILT_ROW=2150*S;
const I64 SQLO=1224744871391LL, SQHI=1224744871392LL;
const I64 TAIL_FORCE=16000000000LL, TAIL_TILT=40000000000LL;
const int K=32, M=24;
const array<I64,9> tail{0,0,0,35073000,60300,200,1,1,1};
array<vector<pair<int,int>>,2> shell;
struct Panel{
 R aa,asq,pressure;
 array<vector<pair<R,int>>,2> qplanar;
 Panel(I64 lo,I64 hi):aa(lo,hi),asq(sq(aa)),pressure(asq*R(SQLO,SQHI)*R(878*S,879*S)){
  assert(AMIN<=lo&&lo<=hi&&hi<=AMAX);
  for(int e=0;e<2;e++)for(auto [b,n]:shell[e])qplanar[e].push_back({over(times(asq,b),9),n});
 }
};
I64 absbound(R x){return max(-x.lo,x.hi);}
R hull(R x,R y){return R(min(x.lo,y.lo),max(x.hi,y.hi));}
void init_shell(){
 assert(I128(2)*SQLO*SQLO<I128(3)*S*S&& I128(2)*SQHI*SQHI>I128(3)*S*S);
 for(int e=0;e<2;e++){
  map<int,int> m;
  for(int i=-K;i<=K;i++)for(int j=-K;j<=K;j++){
   int x=3*i+e,y=3*j+e;m[x*x+x*y+y*y]++;
  }
  for(auto [b,n]:m)shell[e].push_back({b,n});
 }
}
// Full positive plane power sums for s=3..8, with finite outer remainder.
// Need only Q3,Q4,Q6,Q7 unless derivatives are requested.
array<R,9> sums(const Panel &P,int e,R z,bool derivatives,bool planar){
 R zz=sq(z);
 array<R,9> Q{};
 for(auto [b,n]:P.qplanar[e]){
  if(planar&&b.lo==0&&b.hi==0)continue;
  R p=inv(b+zz),p2=sq(p),p3=p*p2,p4=sq(p2),p6=sq(p3),p7=p*p6;
  Q[3]=Q[3]+times(p3,n);
  Q[4]=Q[4]+times(p4,n);
  Q[6]=Q[6]+times(p6,n);
  Q[7]=Q[7]+times(p7,n);
  if(derivatives){
   Q[5]=Q[5]+times(p4*p,n);
   Q[8]=Q[8]+times(sq(p4),n);
  }
 }
 for(int s=3;s<=8;s++)Q[s].hi+=tail[s];
 return Q;
}
R curv(const Panel&P,R z){
 auto Q=sums(P,1,z,true,false);
 return times(Q[4]-Q[7] + sq(z)*(times(Q[5],-8)+times(Q[8],14)),12);
}
R tiltprime(const Panel&P,R z){
 auto Q=sums(P,1,z,true,false);
 R lambda=R::p(800000000000LL),r=times(sq(z),-3)+lambda*z;
 R mix=(times(z,-12)+lambda)*Q[4]+(times(z,18)-lambda)*Q[7]+r*z*(times(Q[5],-8)+times(Q[8],14));
 return times(mix,12);
}
I64 reference(I64 lo,I64 hi){
 // Any t in [.55,.70] works if the interval signs pass.
 // This interpolant is only for choosing a convenient exact fixed-point rational t.
 R q=times(R::p((lo+hi)/2-772100000000LL),10),p=R::p(-120429649);
 for(I64 c: {-738978505LL,-5440854610LL,-61773168131LL,630385284724LL})p=p*q+R::p(c);
 I64 t=(p.lo+p.hi)/2;
 assert(HLO<=t&&t<=HHI);
 return t;
}
struct Result {R W,F; I64 d0,d1,curv,tilt;};
Result evaluate(I64 lo,I64 hi){
 Panel P(lo,hi);
 I64 t=reference(lo,hi);
 R F=P.pressure, W=over(times(P.pressure,4),5);
 auto Z=sums(P,0,R::p(0),false,true);
 W=W+times(Z[3]-Z[6],6);
 for(int m=1;m<=M;m++){
  R z=R::p(t*m),lm=R::p(m*800000000000LL),r=times(sq(z),-3)+lm*z;
  auto calc=[&](int e){
    auto Q=sums(P,e,z,false,false);
    R g=Q[4]-Q[7];
    return make_pair(times(z*g,12),times((Q[3]-Q[6])+r*g,12));
  };
  auto [f,w]=calc(1);
  if(m>=2){
   auto [f2,w2]=calc(0);
   f=hull(f,f2);w=hull(w,w2);
  }
  F=F+times(f,m);
  W=W+w;
 }
 F=F+R(0,TAIL_FORCE);
 W=W+R(-TAIL_TILT,TAIL_TILT);
 I64 rho=absbound(F);
 I64 d0=ceilD(I128(rho)*S,2000*S-FORCE_ROW);
 I64 d1=d0,kap=2000*S;
 for(int j=0;j<2;j++){
  R tube(max(HLO,t-d1),min(HHI,t+d1));
  kap=max(kap,curv(P,tube).lo);
  d1=min(d1,ceilD(I128(rho)*S,kap-FORCE_ROW));
 }
 I64 deriv=absbound(tiltprime(P,R(max(HLO,t-d1),min(HHI,t+d1))))+TILT_ROW;
 I64 err=ceilD(I128(d1)*deriv,S);
 return {W+R(-err,err),F,d0,d1,kap,deriv};
}
void cover(I64 lo,I64 hi,int sign){
 struct B{I64 a,b;int d;};
 vector<B> v{{lo,hi,0}};
 I64 min_margin=numeric_limits<I64>::max();
 int leaves=0,maxdepth=0;
 while(!v.empty()){
  B b=v.back();v.pop_back();
  Result y=evaluate(b.a,b.b);
  I64 m=(sign<0?-y.W.hi:y.W.lo);
  if(m>0){leaves++;maxdepth=max(maxdepth,b.d);min_margin=min(min_margin,m);continue;}
  if(b.d>=23||b.b-b.a<=1){
    cerr<<"FAIL "<<b.a<<" "<<b.b<<" W "<<y.W.lo<<" "<<y.W.hi<<" F "<<y.F.lo<<" "<<y.F.hi<<" rho0 "<<y.d0<<" rho1 "<<y.d1<<" slope "<<y.curv<<" tilt "<<y.tilt<<"\n";exit(1);
  }
  I64 mid=(b.a+b.b)/2;
  v.push_back({mid,b.b,b.d+1});v.push_back({b.a,mid,b.d+1});
 }
 cout<<"PASS "<<lo<<" "<<hi<<" "<<sign<<" leaves "<<leaves<<" depth "<<maxdepth<<" min_signed_margin "<<min_margin<<"\n";
}
int main(int argc,char **argv){
 init_shell();
 if(argc==4){cover(stoll(argv[1]),stoll(argv[2]),stoi(argv[3]));return 0;}
 if(argc==3){
  Result y=evaluate(stoll(argv[1]),stoll(argv[2]));
  cout<<"W "<<y.W.lo<<" "<<y.W.hi<<" F "<<y.F.lo<<" "<<y.F.hi<<" r0 "<<y.d0<<" r1 "<<y.d1<<" slope "<<y.curv<<" tilt "<<y.tilt<<"\n";return 0;
 }
 assert(argc==1);
 cover(718000000000LL,772000000000LL,-1);
 cover(772200000000LL,845000000000LL,1);
}
