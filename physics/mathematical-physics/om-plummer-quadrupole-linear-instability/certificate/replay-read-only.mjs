import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { createHash } from 'node:crypto';
import { constants, createContext, runInContext } from 'node:vm';

// Read-only entry point for the public OM-Plummer r_a/b_c=1 certificate.
// Uses the exact frozen functional kernels; this is not a second implementation.
const MANIFEST_SHA = '99d821b439d9cb5780840e6019e5419583f14429a1f829dc1957b428645c4feb';
const SHA = (bytes) => createHash('sha256').update(bytes).digest('hex');
const digestJSON = (value) => SHA(JSON.stringify(value));
const [archivePath, mode = '--files-only', ...extra] = process.argv.slice(2);
if (!archivePath || extra.length || !['--files-only', '--full'].includes(mode)) {
  throw Error('Usage: node replay-read-only.mjs /path/to/certificate [--files-only|--full]');
}
const need = (ok, what) => { if (!ok) throw Error('Verification stopped: ' + what); };
const archive = resolve(archivePath);
const read = (path) => readFileSync(resolve(archive, path));
const manifestBytes = read('ARCHIVE-MANIFEST.json');
need(SHA(manifestBytes) === MANIFEST_SHA, 'public certificate manifest');
const manifest = JSON.parse(manifestBytes);
need(manifest.schema === 'om-plummer-public-numerical-certificate-v1' &&
  manifest.files.length === 18, 'exact public input file count');
const files = new Map();
for (const row of manifest.files) {
  const path = row.target;
  need(/^[a-zA-Z0-9_.\/-]+$/.test(path) && path.split('/').every(p => p && p !== '.' && p !== '..') &&
    !files.has(path), 'unexpected archive path: ' + path);
  const data = read(path);
  need(data.length === row.bytes && SHA(data) === row.sha256, 'exact bytes: ' + path);
  files.set(path, data);
}
const get = (name) => JSON.parse(files.get(name));
if (mode === '--files-only') {
  console.log(JSON.stringify({ exactFiles: 19, numericalReplay: false, manifest: MANIFEST_SHA }));
} else {
  const kernel = get('frozen/angle-and-orbit-code.json');
  const outer = get('frozen/action-and-threshold-code.json');
  const input = get('frozen/author-manifest.json');
  const final = get('run/final-cursor.json');
  const receipt = get('run/author-directed-receipt.json');
  const tiles = Array.from({ length: 13 }, (_, i) =>
    get('frozen/tiles-' + String(i).padStart(2, '0') + '.json')).flat();
  need(tiles.length === 4114 && digestJSON(tiles) === input.tileArraySha, 'tile count/digest');
  need(final.manifest === SHA(files.get('frozen/author-manifest.json')) &&
    final.cursor === tiles.length && final.points === 71683 && final.area === 2 &&
    final.batches.length === 27, 'terminal cursor identity');
  const context = createContext(constants.DONT_CONTEXTIFY ?? Object.create(null),
    { codeGeneration: { strings: false, wasm: false } });
  // Only the exact hash-pinned numerical functions above are evaluated.
  const fn = (code) => runInContext('(' + code + ')', context, { timeout: 1000 });
  const gauss = fn(kernel.gauss), cheb = fn(kernel.cheb);
  const major = fn(outer.major), angle = fn(kernel.angle), point = fn(kernel.point);
  const GL = {}, W = {};
  for (let n = 2; n <= 9; n++) GL[n] = gauss(n);
  for (const k of Object.keys(kernel.keys)) W[k] = cheb(Number(k), kernel.keys[k]);
  need(digestJSON(GL) === kernel.GaussTableSha && digestJSON(W) === kernel.ChebTableSha,
    'Gauss and Chebyshev table digests');
  const norm = fn('()=>{' + outer.norm + '}')();
  const tails = fn(outer.tail)();
  const amplitude = fn(outer.radialAmplitude)(237,10000,4096);
  need(norm.normUpperNumerator === receipt.comparison.dirichletNormUpper &&
    tails.weak === receipt.comparison.weakAdverseUpper &&
    tails.radial === receipt.comparison.radialAdverseUpper &&
    amplitude.N === 4096, 'rational norm, amplitude and tail bounds');

  // Exact rational arithmetic for the stored binary64 tile ledger.
  const gcd = (a,b) => { if (a < 0n) a = -a; while (b) [a,b] = [b,a%b]; return a; };
  const F = (n,d=1n) => {
    need(d !== 0n, 'rational denominator');
    if (d < 0n) [n,d] = [-n,-d];
    const g = gcd(n,d); return [n/g,d/g];
  };
  const A = ([a,b],[c,d]) => F(a*d+b*c,b*d);
  const S = (a,[c,d]) => A(a,[-c,d]);
  const M = ([a,b],[c,d]) => F(a*c,b*d);
  const D = (a,[c,d]) => M(a,[d,c]);
  const ge = ([a,b],[c,d]) => a*d >= c*b;
  const pow = ([a,b],n) => F(a**BigInt(n),b**BigInt(n));
  const dv = new DataView(new ArrayBuffer(8));
  const dyadic = (x) => {
    need(Number.isFinite(x), 'finite binary64 value');
    dv.setFloat64(0,x);
    const raw = dv.getBigUint64(0), b = Number((raw >> 52n) & 2047n);
    const f = (raw & ((1n<<52n)-1n)) | (b ? 1n<<52n : 0n);
    const e = (b || 1)-1023-52, n = raw >> 63n ? -f : f;
    return e >= 0 ? F(n << BigInt(e)) : F(n,1n << BigInt(-e));
  };
  const ceilScaled = ([n,d]) => (n * 10n**18n + d - 1n)/d;
  const floorScaled = ([n,d]) => (n * 10n**18n)/d;
  const Cn = (n,r) => {
    let B = 1n; for (let j = 1; j <= n; j++) B = B * BigInt(n+j) / BigInt(j);
    return D(F(2n**BigInt(2*n),BigInt(2*n+1)*B*B),pow(S(dyadic(r),F(1n)),2*n));
  };
  // Partition verification compares exact endpoints. IEEE ordering/equality is
  // exact for these finite dyadic endpoints; no floating area tolerance is used.
  for (let c = 0; c < 2; c++) {
    const entries = tiles.filter(row => row[0] === c);
    const cuts = [...new Set(entries.flatMap(([,l,u]) => [l,u]))].sort((a,b)=>a-b);
    need(cuts[0] === 0 && cuts.at(-1) === 1 && entries.every(([,l,u,v,w]) =>
      0 <= l && l < u && u <= 1 && 0 <= v && v < w && w <= 1), 'chart bounds ' + c);
    for (let j = 0; j+1 < cuts.length; j++) {
      const spans = entries.filter(([,l,u]) => l <= cuts[j] && cuts[j+1] <= u)
        .map(([, , , v,w]) => [v,w]).sort((a,b)=>a[0]-b[0]);
      let stop = 0;
      for (const [v,w] of spans) { need(v === stop, 'gap/overlap in chart ' + c); stop = w; }
      need(stop === 1, 'incomplete chart ' + c);
    }
  }
  let eSum = F(0n), targetNodes = 0;
  const cache = {};
  for (const [c,l,u,v,w,nx,ny,rx,ry,mx,my,e] of tiles) {
    need(nx >= 2 && nx <= 9 && ny >= 2 && ny <= 9 && rx > 1 && ry > 1 &&
      (c === 0 || c === 1), 'disk domain');
    need(major(c,[l,u],[v,w],[rx,0],cache,{N:outer.args.Nangle}).M <= mx &&
      major(c,[l,u],[v,w],[0,ry],cache,{N:outer.args.Nangle}).M <= my, 'complex-disk majorant');
    need(ge(dyadic(e),A(M(dyadic(mx),Cn(nx,rx)),M(dyadic(my),Cn(ny,ry)))), 'row error');
    const area = M(S(dyadic(u),dyadic(l)),S(dyadic(w),dyadic(v)));
    eSum = A(eSum,M(area,dyadic(e)));
    targetNodes += nx*ny;
  }
  const E = ceilScaled(eSum);
  need(targetNodes === 71683 && E.toString() === receipt.comparison.outerErrorUpper, 'outer ledger total');

  const dn = x => x - Math.abs(x)*4.5e-16 - Number.MIN_VALUE;
  const up = x => x + Math.abs(x)*4.5e-16 + Number.MIN_VALUE;
  let s = [0,0], seenTiles = 0, seenNodes = 0;
  for (const [i,b] of final.batches.entries()) {
    need(b.lo === seenTiles && b.hi > b.lo && b.hi <= tiles.length, 'batch cursor ' + i);
    const result = point(tiles.slice(b.lo,b.hi),major,angle,W,GL,{max:2700, pointTol:2e-6});
    need(!result.error && !result.overTol && result.fail.length === 0 &&
      result.nn === b.nodes && result.first === b.hi-b.lo && result.receipts.length === result.first &&
      result.area === b.area && result.mx === b.maxWidth &&
      digestJSON(result.receipts) === b.receiptsSha &&
      result.pointSum[0] === b.pointSum[0] && result.pointSum[1] === b.pointSum[1], 'batch ' + i);
    seenTiles = b.hi; seenNodes += result.nn;
    s = [dn(s[0]+result.pointSum[0]),up(s[1]+result.pointSum[1])];
    console.log(JSON.stringify({ batch: i+1, tiles: seenTiles, nodes: seenNodes, rowDigest: b.receiptsSha }));
  }
  const V = receipt.comparison;
  need(seenNodes === 71683 && seenTiles === 4114 && s[0] === final.pointSum[0] &&
    s[1] === final.pointSum[1] && floorScaled(dyadic(s[0])).toString() === V.rawPositiveQuadratureLower &&
    ceilScaled(dyadic(s[1])).toString() === V.rawPositiveQuadratureUpper, 'terminal point interval');
  const signed = floorScaled(dyadic(s[0])) - E - BigInt(V.weakAdverseUpper) - BigInt(V.radialAdverseUpper);
  const N = BigInt(V.dirichletNormUpper);
  const gap = signed - N, ratio = signed*10n**12n/N;
  need(gap > 0n && gap.toString() === V.normGapLower &&
    ratio.toString() === V.rayleighRatioLower, 'strict certified test');
  console.log(JSON.stringify({ exactFiles:19, checkedDisks:8228, batches:27, tiles:4114,
    nodes:71683, pointSum:s, outerUpperUnits:String(E), gapLowerUnits:String(gap),
    ratioLowerUnits:String(ratio), gapUnit:'1e-18', ratioUnit:'1e-12' }));
}
