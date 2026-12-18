# A uniform quantitative bound for the flat-floor pentagon family

This verifies the printed family in [Part II of the paper](../proof.md): for every real `0 < e ≤ 1/100`, take the convex hull of `(0,0), (e,0), (1,e), (1,1), (0,1)` and normalize by the exact map `(x,y) ↦ (x/e, e*y/A)`, with `A` the original planar area. The normalized pentagon has area one and exact unit floor. For three independent uniform samples, the measurable event that all three lie on the frontier of the hull with that floor adjoined has probability **strictly greater** than `1644157209101/7881787089701`.

`SylvesterFamily.all_small_floor_pentagons` in `FamilyTheorem.lean` proves this for the actual normalized product measure. It reuses the [earlier fixed-pentagon certificate](../lean-flat-floor-quantitative/) and its exact count, without any new grid enumeration. The same disjoint boxes lie in a common rectangle, and a point on the old hull frontier remains on the frontier when the floor is shortened, because it still belongs to the new hull. Their unnormalized total mass is at least `69413193/332750000`, already strictly larger than the printed fraction. The proof maps the parameterized normalized restriction of planar measure to the true area-one pentagon. These are lower bounds, not the exact probabilities, and not a Part I or unanchored Sylvester result.

The parameterized polygon and raw grid-transfer proofs adapt the authors' adjacent fixed-pentagon sources `SylvesterPentagonIdentity.lean` and `SylvesterBoxes.lean`.

## Replay

With Lean 4.24.0 and a **trusted prepared** package cache matching the original project's nine-dependency lock, run:

```sh
LEAN_PACKAGES=/absolute/path/to/prepared/.lake/packages bash verify.sh
```

Set `LEAN_BIN` to the exact compiler if needed and `SYLVESTER_BASE` to the original `lean-flat-floor-quantitative` directory if replaying a detached copy. The default compiles the required prior modules from their checked sources and then the four new proof modules in an isolated directory. It does not download anything or write to the caches. If you already have the prior compiler-matched and exact-source-checked Sylvester outputs in an isolated directory, set `SYLVESTER_BASE_OLEANS` to that directory to trust and reuse them. The script checks source hashes, the compiler, locked package checkout revisions, and the exact named standard-axiom reports. Prepared dependency binaries are trusted; the script does not reconstruct Mathlib.
