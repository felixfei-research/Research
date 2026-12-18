# Uniqueness and Universal Sobolev Stability of Zero-Initial Mori–Zwanzig Histories

This Lean addendum to the [verified P.12 graph-history construction](https://github.com/felixfei-research/Research/tree/bb80d4f1a58561e33d6f617cab8c2071b0ef536e/physics/mathematical-physics/mori-zwanzig-observed-history/lean-p12-graph) proves uniqueness of the original zero-initial integrated graph histories (H.1) with locally integrable projected trajectories. The orthogonal state is unique at every nonnegative time, and the projected trajectory is unique almost everywhere on the positive half-line. The graph-valued path is continuous in the graph norm.

With the same causal weighted input and the printed Sobolev assumptions, the P.12 estimate consequently holds for any pair of these original graph histories, not just the constructed pair. The principal declarations are `MZResidue.actual_zero_initial_graph_history_unique` and `MZResidue.P12_any_original_zero_initial_graph_histories`. The addendum concerns zero initial data only.

Use Lean 4.24.0 and the locked Mathlib commit from the base. For a serial add-on replay, set `P12_BASE_SOURCE` to the exact verified public base directory, `P12_BASE_OLEANS` to its already verified compiler output directory, and set `LEAN_BIN` and `MATHLIB_PACKAGES` as in the base replay documentation. Then run `bash replay-addendum.sh`. This compiles only the three addendum modules and the four-declaration audit, using separate writable output.

The base README normally removes its scratch directory at exit. To keep verified compiler output for this addendum, reserve a new absolute directory, set `P12_BASE_OLEANS` to it, and add the following lines immediately after the successful `TMPDIR="$scratch/out" bash replay.sh` line in the base recipe, before that recipe exits:

```sh
: "${P12_BASE_OLEANS:?Set a new absolute directory for verified base output}"
mkdir -- "$P12_BASE_OLEANS"
set -- "$scratch"/out/mz-p12-graph-replay.*
test "$#" -eq 1
test -f "$1/VerifyP12Graph.log"
cp -- "$1"/*.olean "$1/VerifyP12Graph.log" "$P12_BASE_OLEANS/"
```

Use only output from the exact successful base replay. The addendum is not a replacement for checking the base inputs and locked dependencies.
