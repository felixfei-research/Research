# Cover times and positive local times on compact real trees

`CompactTreeLocalTimes.actual_cover_equals_positive_time` formalizes the equality of the cover time and the infimum of times when local time is positive everywhere, with explicit compact-tree process inputs, in [Cover times and strictly positive local times on compact real trees](https://github.com/felixfei-research/Research/blob/5ef2d7594b3689c5811a84ffcb4d473467ca463f/mathematics/probability/compact-real-tree-cover-local-times/proof.md). Both sets of times are almost surely nonempty. The statement uses the actual first-hit definitions for the shifted full and finite-skeleton cover times, and allows the disjoint graft family to vary with the skeleton or be empty.

The proof derives a positive-label atomlessness statement at the shifted trace stop from the Itô excursion first-moment law. It tests graft exceptions measurably on a countable dense set and basis, proves their nullity under the independent driver law, and obtains the almost-sure finite-skeleton dichotomy. It also proves finiteness via the second Ray–Knight identity, a summable Gaussian supremum tail and Borel–Cantelli. The occupation formula, strict displaced first hits and almost-sure subsequences of the shifted-hit approximations then give the two inequalities for the cover identity.

The external inputs are the continuous occupation-density model with full support, rooted arc geometry and the common continuous driver for grafts, the finite-skeleton trace and conditional graft laws including skeleton positivity, the cited Itô excursion first-moment and support properties, the second Ray–Knight identity with summable Gaussian tails, and the shifted-hit convergence inputs of Andriopoulos, Croydon, Margarint and Ménard (Lemmas 2.3 and 2.6). The supplement does not construct the resistance-form diffusion or the continuous Gaussian and squared Bessel fields, or assert an unconditional Lean theorem for all compact real trees.

## Prepared replay

Use official Lean 4.24.0 with the pinned Mathlib and package artifacts. The first argument is the exact existing public `lean/GraftSeparation.lean` from the linked manuscript commit. The second is a prepared Lake project whose package checkouts and build artifacts match `lake-manifest.json`.

```sh
./verify.sh /path/to/GraftSeparation.lean /path/to/prepared-lake-project
```

The verifier checks the pins, compiles only in scratch, and audits the named atomlessness, dichotomy, Ray–Knight growth and cover-identity statements.
