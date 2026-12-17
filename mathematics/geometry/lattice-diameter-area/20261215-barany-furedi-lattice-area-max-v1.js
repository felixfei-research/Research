const text=console.log;
const cache=new Map();
function words(a,t){
 let key=a*1000+t;if(cache.has(key))return cache.get(key);
 let pre=[0],ans=[];
 function rec(lo,b,hi,d){
  let j=pre.length;
  if(j==a){ans.push(pre.concat(t));return}
  let v0=Math.floor(t*j/a)
  for(let v=v0;v<=v0+1;v++){
   let l=lo,p=b,h=hi,q=d;
   for(let i=0;i<j;i++){
    let x=pre[i];
    if((v-x-1)*p>l*(j-i)){l=v-x-1;p=j-i}
    if((v-x+1)*q<h*(j-i)){h=v-x+1;q=j-i}
   }
   if((t-v-1)*p>l*(a-j)){l=t-v-1;p=a-j}
   if((t-v+1)*q<h*(a-j)){h=t-v+1;q=a-j}
   if(l*q<h*p){pre.push(v);rec(l,p,h,q);pre.pop()}
  }
 }
 rec(t-1,a,t+1,a);cache.set(key,ans);return ans;
}
const stack=new Int32Array(500)
function valid(A,p,q,sign){
 let h=0;
 for(let i=p;i<=q;i++){
  while(h>1){
   let j=stack[h-1],k=stack[h-2];
   if(sign*((i-k)*(A[j]-A[k])-(j-k)*(A[i]-A[k]))>0)break;
   if(sign*((i-k)*(A[j]-A[k])-(j-k)*(A[i]-A[k]))<=k-i)return 0;
   h--
  }
  stack[h++]=i
 }
 let b=1;
 for(let i=1;i<h;i++){
  let j=stack[i-1],k=stack[i];
  for(let l=j+1;l<k;l++)if(sign*((A[k]-A[j])*(l-j)-(A[l]-A[j])*(k-j))>=k-j)return 0;
  let x=k-j,y=Math.abs(A[k]-A[j]);
  while(y){let z=x%y;x=y;y=z}
  b+=x
 }
 return b
}
const lists=new Map();
function bands(a,L0,H0,La,Ha,hole){
 let key=[a,L0,H0,La,Ha,hole].join(':');if(lists.has(key))return lists.get(key);
 // h=right endpoint; g=next left minus one. endpoints fixed; one interior missing optional
 let all=new Map();
 for(let s=L0;s<=H0;s++)for(let e=La;e<=Ha;e++)for(let w of words(a,e-s)){
  let z=w.map(x=>x+s); z[0]=L0;z[a]=La;
  for(let j=0;j<=(hole?1:0);j++){
   let f=z.slice();if(j)f[hole]--;
   let g=f.map(x=>x+1);g[0]=H0+1;g[a]=Ha+1;if(hole)g[hole]++;
   let key=f.join(',');if(!all.has(key))all.set(key,[f,g])
  }
 }
 let res=[...all.values()];lists.set(key,res);return res
}
function finite(n){
 lists.clear();let total=0,remain=0,fail=0,L=new Int32Array(200),R=new Int32Array(200)
 for(let d=0;d<=1;d++)for(let r=0;r<=4-2*d;r++)for(let s=0;s<=r && r+s<=4-2*d;s++)
 for(let a=1;a<=Math.floor((n-1)/3);a++){
  let m=n-a,w=n+a;
  if(n===7&&a===2&&r===4)continue;
  for(let t=r+s+1;t<w && 2*t<=w+r+s;t++){
   lists.clear();
for(let e=0;e<=(d?w+1:0);e++){
    if(d&&e==0)continue;
    // d=1: U y=0..a (codes 1..a+1), V y=0..a (codes a+2..2a+2), W y=a+1..n-1 (codes 2a+3..w+1)
    
    let u=e-1,v=e-a-2,z=e-2*a-2;
    let U=bands(a,r,r+(u===0),t-s-1-(u===a),t-s-1,u>0&&u<a?u:0);
    let V=bands(a,-1-(v===0),-1,t-n,t-n+(v===a),v>0&&v<a?v:0);
    let W=bands(m,t-s-1-(u===a),t+(v===a),n-1-(v===0),n+r+(u===0),z>0?z:0);
    for(let [f,g] of W){
     total++;
     for(let j=0;j<=m;j++){R[a+j]=f[j];L[a+j]=g[j]-n}
     if(!valid(R,a,n,1)||!valid(L,a,n,-1))continue;
     let ok=[];
     for(let [p,q] of U){
      for(let j=0;j<a;j++){R[j]=p[j];L[n+a-j]=q[a-j]}
      if(valid(R,0,n,1)&&valid(L,a,w,-1))ok.push([p,q])
     }
     if(!ok.length)continue;
     for(let [p,q] of V){
      for(let j=0;j<a;j++){R[n+a-j]=n+p[a-j];L[j]=q[j]}
      if(!valid(R,a,w,1)||!valid(L,0,n,-1))continue;
      for(let [pp,qq] of ok){
       for(let j=0;j<a;j++){R[j]=pp[j];L[n+a-j]=qq[a-j]}
       let b=valid(R,0,w,1),c=valid(L,0,w,-1);
       if(!b||!c)continue;
       remain++;
       if(b+c+r+s-2+2*d>7)continue;
       fail++;
       if(fail<5)text([n,a,r,s,t,e,b,c,Array.from(R.slice(0,w+1)),Array.from(L.slice(0,w+1))])
      }
     }
    }
   }
  }
 }
 text({n,total,remain,fail}); if(fail)throw Error("unresolved")
}
for(let n=6;n<=22;n++)finite(n)
