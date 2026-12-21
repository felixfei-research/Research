# Directed sign certificate for the OM–Plummer quadrupole proof

The two numerical kernels and the 13 ordered tile shards are the original byte-for-byte inputs. The input manifest, expected batch ledger, and expected comparison record provide the mathematical fields needed to reproduce the sign test.

Run from this directory with Node.js 22.8 or newer on an IEEE-754 binary64 V8 runtime (tested with Node.js 24):

```sh
node replay-read-only.mjs . --files-only
node replay-read-only.mjs . --full
```

The first command checks the manifest and all 18 input files. The second regenerates the quadrature tables, checks the exact tiling and 8,228 disk majorants, replays all 27 batches (4,114 tiles; 71,683 nodes), and verifies the directed final comparison. It needs no added packages, network, or output files. The replay may take approximately half an hour, depending on hardware.

The final comparison gives a gap of at least `38423758278304` in units of `10^-18` and a Rayleigh quotient of at least `1.020199845184` at the test parameter `1/1000`. See the manuscript's reproduction appendix for the analytic enclosures and the interpretation of this test.
