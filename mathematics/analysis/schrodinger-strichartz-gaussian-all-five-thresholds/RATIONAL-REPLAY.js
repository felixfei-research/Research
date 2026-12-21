// Exact mixed-norm Strichartz threshold moments over Q or Q(sqrt(k)).
// Rational pairs [a,b] represent a/b; field pairs [x,y] represent x+y*sqrt(k).
// Executes only arithmetic and emits stdout; no input, dependencies, or file writes.
function replay(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b];}return a;};
 const R=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero");if(b<0){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];};
 const plus=(x,y)=>R(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),mul=(x,y)=>R(x[0]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],div=(x,y)=>R(x[0]*y[1],x[1]*y[0]),sg=x=>x[0]>0?1:x[0]<0?-1:0;
 const final=[];
 for(let d=1;d<=5;d++){
  const k=d===3?7:d===4?15:0,rr=R(k),zero=R(0);
  const F=(a,b=1,c=0,e=1)=>[R(a,b),R(c,e)];
  const A=(x,y)=>[plus(x[0],y[0]),plus(x[1],y[1])],N=x=>[neg(x[0]),neg(x[1])],M=(x,y)=>[plus(mul(x[0],y[0]),mul(mul(x[1],y[1]),rr)),plus(mul(x[0],y[1]),mul(x[1],y[0]))],
    D=(x,y)=>{const yc=[y[0],neg(y[1])],v=M(x,yc),p=M(y,yc)[0];return [div(v[0],p),div(v[1],p)];};
  const C=(x,a,b=1)=>M(x,F(a,b)),pp=(x,j)=>j===0?F(1):M(x,pp(x,j-1)),S=(...a)=>a.reduce(A,F(0)),bin=(x,j)=>j===0?F(1):D(M(A(x,F(1-j)),bin(x,j-1)),F(j));
  const sign=x=>{const a=sg(x[0]),b=k?sg(x[1]):0;if(a===0||b===0||a===b)return a||b;const z=sg(plus(mul(x[0],x[0]),neg(mul(rr,mul(x[1],x[1])))));return z===0?0:z>0?a:b;};
  const lambda=d===1?F(1,5):d===2?F(1,3):d===3?F(3,19,2,19):d===4?F(2,11,1,11):F(3,5),a=D(F(1),lambda),b=D(C(lambda,2),C(A(F(1),N(lambda)),d)),s=M(a,b);
  const X=d===2?new Map([[2,F(1)],[128,F(1)]]):new Map([[d===1?2:1,F(1)]]);
  const single=v=>new Map([[0,v]]),PA=(a,b,c=F(1))=>{const p=new Map(a);for(const[j,v]of b)p.set(j,A(p.get(j)??F(0),M(v,c)));return p;};
  const PS=(p,c)=>new Map([...p].map(([k,v])=>[k,M(v,c)]));
  const PM=(p,q)=>{const out=new Map;for(const[i,a]of p)for(const[j,b]of q)out.set(i+j,A(out.get(i+j)??F(0),M(a,b)));return out;};
  function lag(j,n,x){let u=new Map,w=single(F(1));for(let i=0;i<=j;i++){u=PA(u,w,C(bin(A(F(j),n),j-i),(-1)**i));w=PS(PM(w,x),F(1,i+1));}return u;};
  function mom(p,l,m){let s=F(0);for(const [j,v] of p){let z=F(1);
    if(m==="cart"){const i=j%64,k=j>>6;if(i%2||k%2){continue;}for(const n of [i,k]){for(let w=1;w<n;w+=2)z=M(z,C(l,w,2));}}
    else for(let i=0;i<j;i++)z=M(z,C(l,d+2*i,2));
    s=A(s,M(z,v));
  }return s;};
  const v=d>=3?lag(2,F(d-2,2),X):PM(new Map([[1,F(1)]]),lag(1,F(d,2),X)), q=d>=3?[lag(4,F(d-2,2),X)]:[lag(3,F(d-2,2),X),...(d===2?[PM(new Map([[2,F(1)],[128,F(-1)]]),lag(2,F(2),X))]:[])];
  function direct(vv,QQ,helical){
   const mh=(p,l)=>mom(p,l,helical||d>=3?"rad":"cart"), V=helical?new Map([[1,F(1)]]):single(F(1));
   const P2=PM(vv,vv),pp2=PM(V,P2),F1=PS(vv,a),c1=helical?F(0):mh(F1,lambda),A0=mh(PM(V,PM(F1,F1)),lambda),p2=mh(pp2,F(1)),cubic=bin(a,2),coef2=A(M(b,A0),C(M(bin(b,2),pp(c1,2)),2));
   if(sign(A(coef2,N(M(s,p2))))!==0)throw Error("nonzero quadratic d="+d+" helical "+helical);
   const apply=coeffs=>{
    let W=new Map;for(let i=0;i<QQ.length;i++)W=PA(W,QQ[i],F(coeffs[i]??0));
    const f2=PA(PS(W,a),P2,cubic),c2=helical?F(0):mh(f2,lambda),d1=helical?F(0):mh(PM(F1,f2),lambda),e0=mh(PM(PM(V,V),PM(f2,f2)),lambda);
    const q2=mh(PM(PM(V,V),PM(W,W)),F(1));
    return S(M(b,e0),M(bin(b,2),S(C(M(c1,d1),4),pp(A0,2),C(pp(c2,2),2))),C(M(bin(b,3),M(pp(c1,2),A(A0,c2))),6),C(M(bin(b,4),pp(c1,4)),6),N(M(s,q2)),N(M(bin(s,2),pp(p2,2))));
   };
   const base=apply([]),coefs=QQ.map((Q,j)=>{const rp=apply(QQ.map((_,i)=>i===j?1:0)),rm=apply(QQ.map((_,i)=>i===j?-1:0));const linear=C(A(rp,N(rm)),1,2),quad=A(C(A(rp,rm),1,2),N(base));if(sign(quad)>=0)throw Error("nonnegative quad");return {linear,quad};});
   if(QQ.length===2&&sign(S(apply([1,1]),N(base),...coefs.flatMap(x=>[N(x.linear),N(x.quad)])))!==0)throw Error("cross term");
   const opt=S(base,...coefs.map(({linear,quad})=>N(D(pp(linear,2),C(quad,4)))));
   return {base,coefs,opt};
  }
  const val=direct(v,q,false), vh=d===2?direct(lag(1,F(1),new Map([[1,F(1)]])),[lag(2,F(2),new Map([[1,F(1)]]))],true):null;
  if(d===2&&sign(A(vh.opt,F(86,171)))!==0)throw Error("d2 helical mismatch");
  if(d===5&&(sign(A(val.opt,F(0)))!==1||sign(S(val.base,C(val.coefs[0].linear,2),C(val.coefs[0].quad,4),F(-9534,15625)))!==0))throw Error("d5 explicit trial mismatch");
  const integerBrackets=[[0,0],[-654,-653],[-306,-305],[-307,-306],[-22,-21],[720,721]];
  function bounds(x,l,u){if(!(sign(A(x,F(-l,1000)))>0&&sign(A(x,F(-u,1000)))<0))throw Error("strict sign or bounds d="+d+JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));return [l,u];}
  const bracket=bounds(val.opt,...integerBrackets[d]);
  final.push({d,k,lambda,s,fixed:val,bracket,helical:vh,helBracket:vh?bounds(vh.opt,-503,-502):undefined});
 }
 return JSON.parse(JSON.stringify(final,(_,v)=>typeof v==="bigint"?v.toString():v));
}

console.log(JSON.stringify(replay(),null,2));
