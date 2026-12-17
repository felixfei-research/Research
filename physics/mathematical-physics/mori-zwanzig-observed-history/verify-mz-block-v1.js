"use strict";
const eq = (a,b,msg) => { if(a!==b) throw Error(msg+": "+a+" !== "+b); };
const D=32n, N=3;
const label=(w,i) => (w & (1<<(N-1-i))) ? 1n : -1n;
const rev = w => ((w&1)<<2)|(w&2)|((w&4)>>2);
const parent = Array.from({length:8},(_,w) => {
  let p=1n;
  for(let i=0;i<N-1;i++) p*=label(w,i)===label(w,i+1) ? 3n : 1n;
  return p; // stationary word probability p/32 under flip probability 1/4
});
const sparse=[9n,6n,1n,0n,0n,1n,6n,9n];
const symmetric=sparse.map((p,w) => (p+sparse[rev(w)])/2n);
parent.forEach((p,w) => eq(p,symmetric[w],"exact symmetrization"));
const verify = (weights,reversal) => {
  eq(weights.reduce((s,z) => s+z,0n),D,"word mass");
  for(let i=0;i<N;i++)
    eq(weights.reduce((s,z,w) => s+z*label(w,i),0n),0n,"every phase centered");
  for(let k=1;k<N;k++) {
    let s=0n;
    for(let w=0;w<8;w++) for(let i=0;i<N-k;i++)
      s+=weights[w]*label(w,i)*label(w,i+k);
    eq(s*(2n**BigInt(k)),D*BigInt(N-k),"lag feature k="+k);
  }
  const st=[];
  weights.forEach((p,w) => { if(p>0n) for(let i=0;i<N;i++) st.push({p,w,i}); });
  const M=st.map(a => st.map(c => a.i<N-1 ?
      ((c.w===a.w && c.i===a.i+1) ? D : 0n) :
      ((c.i===0) ? c.p : 0n))); // tick matrix S=M/D
  M.forEach(row => eq(row.reduce((s,z)=>s+z,0n),D,"row sum"));
  st.forEach((c,j) => eq(st.reduce((s,a,i)=>s+a.p*M[i][j],0n),D*c.p,"stationary"));
  if (reversal) {
    const J=st.map(a => st.findIndex(c => c.w===rev(a.w) && c.i===N-1-a.i));
    st.forEach((a,i) => {
      eq(J[J[i]],i,"involution");
      const b=st[J[i]];
      eq(a.p,b.p,"reversal stationary weights");
      eq(label(a.w,a.i),label(b.w,b.i),"reversal fixes readout");
      st.forEach((c,j) => eq(a.p*M[i][j],c.p*M[J[j]][J[i]],"reversed stationary flux"));
    });
  }
  const f=st.map(a=>label(a.w,a.i));
  let v=f.slice();
  for(let k=0;k<=2*N;k++){
    const numer=v.reduce((s,z,i)=>s+st[i].p*f[i]*z,0n);
    const denom=BigInt(N)*D**BigInt(k+1);
    eq(numer*BigInt(N)*2n**BigInt(k),denom*BigInt(Math.max(N-k,0)),"taper lag "+k);
    v=M.map(row=>row.reduce((s,m,j)=>s+m*v[j],0n));
  }
  return st.length;
};
eq(verify(sparse,false),18,"six-word sparse state count");
eq(verify(symmetric,true),24,"symmetric word state count");
console.log("PASS stationarity, finite tick taper, and label-fixing hidden reversal");
