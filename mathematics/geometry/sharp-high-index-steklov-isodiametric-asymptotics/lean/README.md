# Sharp high-index Steklov asymptotics and shape rigidity

This Lean supplement to [the paper](../manuscript.pdf) verifies the sharp
high-index supremum for diameter-one planar convex bodies, the matching
rectangle family, the diameter-product asymptotic, and the shape limits
of saturating sequences. The declarations retain the classical spectral
complement, separated rectangle modes and similarity laws as hypotheses.
They do not construct the classical spectral basis or verify the stronger
nonthin perimeter estimate in the manuscript.

The 72 proof modules were independently rebuilt from these exact sources
with Lean v4.24.0 and the pinned Mathlib libraries, without using previously
built project objects. The proof endpoints use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Replay

From this directory in a clean checkout with Elan installed, use Bash:

```bash
set -eu
lake exe cache get
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c build.order
else
  shasum -a 256 -c build.order
fi
out=$(mktemp -d)
trap 'rm -rf -- "${out:?}"' EXIT
stock=$(env -u LEAN_PATH lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$stock"
while read -r digest source; do
  lean -j 1 -M 4096 -o "$out/${source%.lean}.olean" "$source"
done < build.order
lean -j 1 -M 4096 --stdin <<'LEAN'
import SteklovActualPhysicalIsodiametry
import SteklovActualSaturatedGeometry

#print axioms SharpSteklov.actual_convex_high_index_isodiametric_sharp
#print axioms SharpSteklov.actual_sharp_high_index_diameter_product_limit
#print axioms SharpSteklov.DiameterAlignedBody.actual_saturating_convex_geometry_of_classical_complement
LEAN
```
