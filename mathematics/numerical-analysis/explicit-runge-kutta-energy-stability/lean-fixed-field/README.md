# Fixed-field obstruction for order-five explicit Runge–Kutta methods

Lean formalization of Part II, Theorem 1, of [Energy stability and the order of explicit Runge–Kutta methods](../proof.md).

The main theorem is `RKUniform.classical_five_one_fixed_semibounded_field`. Let an explicit real Runge–Kutta tableau have classical local order at least five, as tested on smooth planar ODEs. For any positive Lipschitz bound, the theorem constructs one compactly supported, jointly (C^1), semibounded nonautonomous field and one unit initial condition at time zero. A single strictly decreasing positive sequence of steps tends to zero, and the squared norm strictly increases on every one of these steps for the original tableau. The constructed Euclidean space has dimension at most the original number of stages plus one.

The construction merges only equivalent evaluations, uses a zero sample to anchor the interpolating field, and combines exact sample slices in disjoint shrinking time windows and spatial shells. The fixed field is obtained by a jointly (C^1) series with summable function and derivative bounds.

## Replay

Use the compiler and prepared dependencies from the adjacent `lean-uniform-certificate/` package. Run `./verify-fixed-field.sh`. The script checks the exact source and dependency revisions, compiles named modules into a disposable directory without updating dependencies, and audits the endpoint and selected mathematical dependencies.
