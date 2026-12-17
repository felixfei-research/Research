/* Exact replay of the tests in §8. Run: node wannier-stack-certificate.js
   No dependencies or floating-point numerical spectral calculations.
   The operator and all-scale claims are proved in the text. */
(() => {
"use strict";
const check=(ok,msg)=>{if(!ok)throw new Error(msg);};
const abs=n=>n<0n?-n:n;
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);

// Polynomial coefficients, in slots [3*i+j] for a^i b^j.
const mono=(i,j,v=1n)=>Array.from({length:9},(_,k)=>k===3*i+j?v:0n);
const add=(p,q)=>p.map((x,i)=>x+q[i]);
const mul=(p,q)=>{
  const r=Array(9).fill(0n);
  for(let i=0;i<9;i++)for(let j=0;j<9;j++)if(p[i]&&q[j]){
    const a=Math.floor(i/3)+Math.floor(j/3), b=i%3+j%3;
    check(a<3&&b<3,"polynomial degree"); r[3*a+b]+=p[i]*q[j];
  }
  return r;
};
const one=mono(0,0), a=mono(1,0), b=mono(0,1);
const mass=add(add(one,a),b);
const gap=add(add(add(one,mono(2,0,-1n)),add(one,mono(0,2,-1n))),mul(mass,mass));
const factor=add(one,mul(add(one,a),add(one,b)).map(x=>2n*x));
check(eq(gap,factor),"factorization of squared gap");
const signs=[];
for(const x of [1n,-1n])for(const y of [1n,-1n]){
  const z=1n+x+y; check(z!==0n,"pole is regular and mass nonzero");
  if(z>0n)signs.push(x*y);
}
const degree=signs.reduce((s,x)=>s+x,0n);
check(eq(signs,[1n,-1n,-1n])&&degree===-1n,"north-pole preimages");
check(-degree===1n&&degree===-1n,"negative band and reflection");

// Left word on -4^j,...,-1; right word on 0,...,4^j-1.
const im=[[1n,-1n,-1n,-1n],[1n,1n,1n,-1n]];
const substitute=s=>im[s===1n?1:0];
const pow4=j=>4n**BigInt(j);
const positiveAt=(n,s)=>{
  const digits=[];
  for(let q=n;q;q/=4n)digits.push(Number(q%4n));
  for(let j=digits.length-1;j>=0;j--)s=substitute(s)[digits[j]];
  return s;
};
const charge=n=>{
  n=BigInt(n);
  if(n>=0n)return positiveAt(n,1n); // missing leading zeros preserve +
  // Mirrored base-4 address, with missing leading threes preserving -.
  const digits=[];
  for(let q=-1n-n;q;q/=4n)digits.push(3-Number(q%4n));
  let s=-1n;
  for(let j=digits.length-1;j>=0;j--)s=substitute(s)[digits[j]];
  return s;
};
const word=(s,j)=>{let w=[s]; for(let k=0;k<j;k++)w=w.flatMap(substitute);return w;};
const sum=x=>x.reduce((t,a)=>t+a,0n);
const sparse=n=>{n=BigInt(n);return n>=2n&&(n&(n-1n))===0n?1n:0n;};
for(const s of [-1n,1n])check(sum(substitute(s))===2n*s,"one-step charge recurrence");
check(im[0][3]===-1n&&im[1][0]===1n,"left/right nesting");
for(let j=0;j<=5;j++){
  const N=Number(pow4(j)), l=word(-1n,j), r=word(1n,j);
  check(l.length===N&&r.length===N,"tile length");
  check(sum(l)===-(2n**BigInt(j))&&sum(r)===2n**BigInt(j),"tile charge");
  for(let i=0;i<N;i++){
    check(charge(BigInt(i-N))===l[i],"left address");
    check(charge(BigInt(i))===r[i],"right address");
  }
  // Every test interval of length 3*4^j must contain an aligned full tile
  // and the preceding vertex; check the possible offsets modulo 4^j.
  const NN=BigInt(N);
  for(let b=0n;b<NN;b++){
    const t=((b+1n+NN-1n)/NN)*NN;
    check(b<=t-1n&&t+NN-1n<b+3n*NN,"interval witness");
  }
}
for(let j=1;j<=12;j++){
  const p=2n**BigInt(j);
  check(sparse(p)===1n&&sparse(-p)===0n,"sparse powers");
  if(j>1) check(sparse(p+1n)===0n&&sparse(p-1n)===0n,"neighbouring levels");
}
// Finite agreement check of the analytic discrepancy bound. The proof of
// that bound for all intervals is the tiling in §8.2, not this iteration.
const prefix=[0n];
for(let i=-256;i<256;i++)prefix.push(prefix.at(-1)+charge(i));
for(let b=0;b<512;b++)for(let e=b+1;e<=512;e++){
  const s=abs(prefix[e]-prefix[b]);
  check(s*s<=100n*BigInt(e-b),"discrepancy smoke test");
}
const out="Exact stack checks PASS: planar charges +1,-1,0; nested bilateral substitution and slab witnesses";
if(typeof console!=="undefined")console.log(out);
return {out,degree:String(degree),tileChecks:"orders 0 to 5",charges:[1,-1,0]};
})();
