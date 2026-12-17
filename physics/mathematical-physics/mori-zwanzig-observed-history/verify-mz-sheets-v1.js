"use strict";
const eq = (a,b,msg) => {
  if (Array.isArray(a)) {
    if (!Array.isArray(b) || a.length !== b.length) throw Error(msg);
    a.forEach((v,i) => eq(v,b[i],msg));
  } else if (a !== b) throw Error(msg + ": " + a + " !== " + b);
};
const b = (...v) => v.map(BigInt);
const dot = (u,v) => u.reduce((s,z,i) => s+z*v[i],0n);
const mul = (k,v) => v.map(x => k*x);
const minus = (u,v) => u.map((z,i) => z-v[i]);
const plus = (u,v) => u.map((z,i) => z+v[i]);
const zero=b(0,0,0,0), one=b(1,1,1,1);
const V=b(3,6,-2,-2), Vr = x => x.map((z,i) => V[i]*z);
const r=[b(4,-5,1,0),b(4,-5,0,1)];
const n=[b(2,1,-3,0),b(2,1,0,-3)];
const triples=[[0,1,2],[0,1,3]], common=b(1,-1,0,0);
// Q3(x) is 3Qx, on unweighted coordinates (uniform weights cancel).
const Q3 = (j,x) => {
  const t=triples[j], s=t.reduce((a,i) => a+x[i],0n);
  return x.map((z,i) => t.includes(i) ? 3n*z-s : 0n);
};
for (let j=0;j<2;j++){
  const s="side " + j;
  for(let i=0;i<4;i++){
    const e=zero.map((_,k) => k===i ? 1n : 0n);
    eq(Q3(j,Q3(j,e)),mul(3n,Q3(j,e)),s+" idempotent Q");
  }
  eq(Q3(j,r[j]),mul(3n,r[j]),s+" r in K");
  eq(Q3(j,n[j]),mul(3n,n[j]),s+" n in K");
  eq(dot(r[j],r[j]),42n,s+" r norm squared");
  eq(dot(n[j],n[j]),14n,s+" n norm squared");
  eq(dot(r[j],n[j]),0n,s+" r,n orthogonal");
  eq(Q3(j,Vr(r[j])),mul(14n,r[j]),s+" active speed 14/3");
  eq(Q3(j,Vr(n[j])),zero,s+" stationary kernel");
  eq(Q3(j,common),mul(3n,common),s+" common trace");
  eq(14n*dot(common,r[j]),3n*dot(r[j],r[j]),s+" trace coefficient 3/14");
  // 21 Q V 1 = 7 Q3 V 1 = -10 r + 27 n.
  eq(mul(7n,Q3(j,Vr(one))),plus(mul(-10n,r[j]),mul(27n,n[j])),s+" residual split");
  eq(Q3(j,one),zero,s+" common resolved constant");
}
const flux=Vr(minus(r[1],r[0]));
eq(flux,b(0,0,2,-2),"nonzero flux");
eq(dot(flux,one),0n,"flux invisible to common resolved line");
// §5.1 stated data: x in (1/64,2/64), min shift 4/64,
// max shift <= 8/64, on an interval of length 64/64.
if (!(0n<1n && 1n<2n && 2n<4n && 4n<=8n && 8n<32n))
  throw Error("one-crossing margins");
console.log("PASS sheet data, interface flux, rank-change crossing margins");
