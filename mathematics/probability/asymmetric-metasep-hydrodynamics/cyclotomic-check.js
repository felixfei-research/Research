"use strict";
// Offret METASEP asymmetric hydrodynamic proof v1, exact finite sanity fixture.
// Run with Node. No dependencies, I/O, randomness, or floating point coefficients.
const polys={
3:[1,-1,1],4:[1,0,0,0,1],5:[1,-1,1,-1,1],6:[1,0,-1,0,1],
7:[1,-1,1,-1,1,-1,1],8:[1,0,0,0,0,0,0,0,1],9:[1,0,0,-1,0,0,1],10:[1,0,-1,0,1,0,-1,0,1]
};
const byL=[];
for(const [Ls,phi] of Object.entries(polys)){
  const L=+Ls,D=phi.length-1; const zeros=()=>Array(D).fill(0n);
  const add=(a,b,c=1n)=>a.map((v,i)=>v+c*b[i]);
  const red=(p)=>{for(let i=p.length-1;i>=D;i--){let c=p[i]; for(let j=0;j<D;j++)p[i-D+j]-=c*BigInt(phi[j]);}return p.slice(0,D);};
  const mul=(a,b)=>{let p=Array(2*D-1).fill(0n);for(let i=0;i<D;i++)for(let j=0;j<D;j++)p[i+j]+=a[i]*b[j];return red(p);};
  const zpow=(n)=>{n=((n%(2*L))+2*L)%(2*L);let p=Array(Math.max(D,n+1)).fill(0n); p[n]=1n;return red(p);};
  const z=Array.from({length:2*L},(_,i)=>zpow(i));
  const pwr=n=>z[((n%(2*L))+2*L)%(2*L)];
  const h=(xs)=>{let ans=pwr(0);for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++)ans=mul(ans,add(pwr(xs[j]-xs[i]),pwr(xs[i]-xs[j]),-1n));return ans;};
  const evalF=(xs)=>{let a=[pwr(0),...xs.map(()=>zeros())];for(const x of xs)for(let j=xs.length;j>0;j--)a[j]=add(a[j],mul(pwr(-2*x),a[j-1]));return a.map(c=>mul(c,h(xs)));};
  let cells=0, tests=0, wrap=0;
  for(let N=1;N<L;N++){
    let S=zeros();
    for(let j=0;j<N;j++)S=add(S,pwr(2*j-(N-1)));
    const collect=[];
    for(let m=1;m<(1<<L);m++){let xs=Array.from({length:L},(_,i)=>i).filter(i=>(m>>i)&1);if(xs.length===N)collect.push([m,xs,evalF(xs)]);}
    const lookup=new Map(collect.map(r=>[r[0],r[2]]));
    for(const [m,xs,X] of collect){cells++;for(const d of [1,-1]){
      const nxt=[];for(const x of xs){
        let y=(x+d+L)%L;if(((m>>y)&1)!==0)continue;
        if(Math.abs(y-x)>1)wrap++;
        nxt.push(lookup.get(m^(1<<x)^(1<<y)));
      }
      for(let j=0;j<=N;j++){let sum=zeros();for(const a of nxt)sum=add(sum,a[j]);
        const eig=add(S,add(pwr(-d*(N+1)),pwr(d*(2*j-(N+1))),-1n));
        const be=mul(eig,X[j]);
        if(sum.some((v,i)=>v!==be[i]))throw Error("failure L="+L+" N="+N+" m="+m+" d="+d+" j="+j);
        tests++;
      }
    }}
  }
  byL.push({L,cells,tests,wrap});
}
const totals=byL.reduce((o,r)=>({cells:o.cells+r.cells,tests:o.tests+r.tests,wrap:o.wrap+r.wrap}),{cells:0,tests:0,wrap:0});
if(totals.cells!==2024 || totals.tests!==22368 || totals.wrap!==1020) throw Error("wrong test coverage");
console.log(JSON.stringify({kind:"exact Z[zeta] modulo cyclotomic Phi_2L",byL,totals}));
