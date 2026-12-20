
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
const I64 S=1000000000LL, DZ=5000000, L=645000000;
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
struct Tab {I64 fmin, curvmin;};
struct Point {I64 flo,dlo,dhi;};
const int K=7,N=4*S/DZ;
array<vector<pair<int,int>>,2> shell;
array<array<Tab,N>,2> cell;
array<array<Point,N+1>,2> point;
const int J=10;
array<array<array<Tab,N>,J>,2> rmq;
R inplane;
I64 pressure; 
void init_shell(){
 for(int e=0;e<2;e++){
  map<int,int> m;
  for(int i=-K;i<=K;i++)for(int j=-K;j<=K;j++){
   int aa=3*i+e,bb=3*j+e;
   m[aa*aa+aa*bb+bb*bb]++;
  }
  for(auto [b,c]:m)shell[e].push_back({b,c});
 }
}
struct Branch { I64 v,cl,dl,dh;};
// For one finite plane, exact interval minimum of each LJ bond and Taylor data.
Branch plane(int e,R asq,R z,bool skip_zero=false){
 I64 V=0; R DD=R::p(0),D=R::p(0);
 R zz=sq(z);
 for(auto [b,n] : shell[e]){
  if(skip_zero&&b==0)continue;
  R q=over(times(asq,b),9)+zz;
  // Min V(q)=q^-6-2 q^-3 at q=1 if possible, else nearest endpoint.
  I64 q0=(q.lo>S?q.lo:(q.hi<S?q.hi:S));
  R iq0=inv(R::p(q0)),iq03=sq(iq0)*iq0;
  V+=n*(sq(iq03-R::p(S)).lo-S);
  R iq=inv(q),p2=sq(iq),p4=sq(p2),p5=p4*iq,p7=p5*p2,p8=sq(p4);
  R g=p4-p7;
  D=D+times(g,12*n);
  DD=DD+times(g,12*n)+times(zz*p5,-96*n)+times(zz*p8,168*n);
 }
 D=D*z;
 return {V,DD.lo,D.lo,D.hi};
}
void init_tables(I64 amin,I64 amax){
 assert(amin>=1145000000&&amax<=1315000000&&amin<=amax);
 R aa(amin,amax),asq=sq(aa);
 pressure=times(R::p(1224740000)*sq(R::p(amin)),878).lo;
 assert(I128(1224740000)*1224740000*2<I128(3)*S*S);
 inplane=R::p(floorD(plane(0,asq,R::p(0),true).v,2));
 for(int e=0;e<2;e++){
  int first=(e==0?L/DZ:0);
  for(int i=first;i<N;i++){
   Branch v=plane(e,asq,R(i*DZ,(i+1)*DZ));
   rmq[e][0][i]=cell[e][i]={v.v,v.cl};
  }
  for(int i=first;i<=N;i++){
   Branch v=plane(e,asq,R::p(i*DZ));
   point[e][i]={v.v,v.dl,v.dh};
  }
  for(int b=1;b<J;b++){
   int k=(1<<b),p=k/2;
   for(int i=first;i+k<=N;i++){
    Tab x=rmq[e][b-1][i],y=rmq[e][b-1][i+p];
    rmq[e][b][i]={min(x.fmin,y.fmin),min(x.curvmin,y.curvmin)};
   }
  }
 }
}
Tab range(int e,I64 lo,I64 hi){
 assert(lo<=hi&&hi<=4*S&&lo>=0);
 assert(e!=0||lo>=L);
 int i=(int)(lo/DZ),j=(int)(hi/DZ);
 if(i==N)i=N-1;
 if(j==N)j=N-1;
 int b=31-__builtin_clz((unsigned)(j+1-i));
 Tab x=rmq[e][b][i],y=rmq[e][b][j+1-(1<<b)];
 return {min(x.fmin,y.fmin),min(x.curvmin,y.curvmin)};
}
// F = Eplane + min pressure and local co-boundary + weighted potentials.
// Multiply F by 12; integer weights remove all per-term weight rounding.
struct Term{int tag,i,j,w;};
struct Model{
 array<Term,10> t;
 array<I64,4> linear;
};
Model make(int f,int g,int h,int cF,int cH){
 array<int,4> steps{1,2*f-1,(2*f-1)*(2*g-1),(2*f-1)*(2*g-1)*(2*h-1)};
 int e4=((steps[0]+steps[1]+steps[2]+steps[3])%3!=0);
 auto cost=[&](int d){return d?cF:cH;};
 I64 P=pressure,b0=cost(f)*6*S,b1=cost(h)*6*S;
 return {{
   Term{1,0,1,2},Term{1,1,2,4},Term{1,2,3,4},Term{1,3,4,2},
   Term{f,0,2,3},Term{g,1,3,6},Term{h,2,4,3},
   Term{int(f+g!=2),0,3,6},Term{int(g+h!=2),1,4,6},Term{e4,0,4,12}
  },{2*P-b0,4*P+b0,4*P+b1,2*P-b1}};
}
struct Box {array<I64,4> x0,x1;int depth;};
I64 evaluate(const Box &b,const Model &model,bool &empty){
 array<I64,5> lo{0},hi{0},mid{0}; array<I64,4> xmid;
 array<I64,4> grad=model.linear;
 I64 nd=inplane.lo*12,nt=nd;
 for(int k=0;k<4;k++){
  xmid[k]=(b.x0[k]+b.x1[k])/2;
  lo[k+1]=lo[k]+b.x0[k];hi[k+1]=hi[k]+b.x1[k];mid[k+1]=mid[k]+xmid[k];
  assert(model.linear[k]>0);
  nd+=floorD(I128(model.linear[k])*b.x0[k],S);
  nt+=floorD(I128(model.linear[k])*xmid[k],S);
 }
 empty=false;
 for(const Term &t : model.t){
  I64 zl=lo[t.j]-lo[t.i],zu=hi[t.j]-hi[t.i],zc=mid[t.j]-mid[t.i];
  if(t.tag==0||t.j-t.i>=3)zl=max(zl,L);
  if(zl>zu){empty=true;return 0;}
  Tab bound=range(t.tag,zl,zu);
  nd+=bound.fmin*t.w;
  // Use exact lower tangent plus curvature remainder, at a nearby grid node.
  I64 anchor=max(t.tag==0?L:I64(0),(max(zl,min(zc,zu))+DZ/2)/DZ*DZ);
  if(anchor>4*S)anchor=4*S;
  const Point &p=point[t.tag][anchor/DZ];
  I64 slope=(p.dlo+p.dhi)/2,slopeErr=max(slope-p.dlo,p.dhi-slope);
  I64 rad=max(llabs(zl-anchor),llabs(zu-anchor));
  I64 cc=range(t.tag,min(zl,anchor),max(zu,anchor)).curvmin;
  I64 ell=p.flo+floorD(I128(slope)*(zc-anchor),S)
    -ceilD(I128(slopeErr)*rad,S)
    +floorD(I128(min(0LL,(long long)cc))*rad*rad,I128(2)*S*S);
  nt+=t.w*ell;
  for(int k=t.i;k<t.j;k++)grad[k]+=t.w*slope;
 }
 for(int k=0;k<4;k++){
  I64 v=(grad[k]>=0?b.x0[k]:b.x1[k])-xmid[k];
  nt+=floorD(I128(grad[k])*v,S);
 }
 return max(nd,nt);
}
bool verify_model(int f,int g,int h,int cc,int hh,I64 target,bool verbose){
 Model model=make(f,g,h,cc,hh);
 vector<Box> stack;stack.push_back(Box{{0,0,0,0},{S,S,S,S},0});
 long long n=0,accepted=0,empties=0; int depth=0;
 I64 witness=numeric_limits<I64>::max();
 while(!stack.empty()){
  Box a=stack.back();stack.pop_back();
  bool empty=false;
  I64 lb=evaluate(a,model,empty);
  ++n;
  if(empty){++empties;continue;}
  if(lb>12*target){++accepted;witness=min(witness,lb);continue;}
  if(a.depth>=42||n>2000000){
   cerr<<"FAILED "<<f<<g<<h<<" boxes "<<n<<" lb "<<lb<<" target "<<12*target<<" gap box:";
   for(int i=0;i<4;i++)cerr<<" ["<<a.x0[i]<<","<<a.x1[i]<<"]";
   cerr<<endl;
   return false;
  }
  int ix=0;
  for(int i=1;i<4;i++)if(a.x1[i]-a.x0[i]>a.x1[ix]-a.x0[ix])ix=i;
  auto b=a;
  a.x1[ix]=b.x0[ix]=(a.x0[ix]+a.x1[ix])/2;
  ++a.depth;++b.depth;depth=max(depth,a.depth);
  stack.push_back(b);stack.push_back(a);
 }
 if(verbose)cout<<f<<g<<h<<" nodes "<<n<<" accepted "<<accepted<<" empty "<<empties<<" depth "<<depth<<" exact_min_12S "<<witness<<endl;
 return true;
}
bool run(I64 lo,I64 hi,I64 target,int cF,int cH,bool verbose){
 init_tables(lo,hi);
 // Mirror boxes have the same objective by reversal.
 for(int i=0;i<8;i++){
  int f=(i>>2)&1,g=(i>>1)&1,h=i&1;
  if(f>h)continue;
  if(!verify_model(f,g,h,cF,cH,target,verbose))return false;
 }
 return true;
}
int main(int argc,char **argv){
 assert(argc==6);
 init_shell();
 I64 a0=stoll(argv[1]),a1=stoll(argv[2]),target=stoll(argv[3]);
 int cF=stoi(argv[4]),cH=stoi(argv[5]);
 if(!run(a0,a1,target,cF,cH,true))return 1;
 cout<<"PASS ["<<a0<<","<<a1<<"] local floor "<<target<<endl;
}
