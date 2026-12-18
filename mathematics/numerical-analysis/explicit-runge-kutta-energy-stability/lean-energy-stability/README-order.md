# Ten-stage Runge–Kutta: local order four

This supplement reuses the published stability module unchanged. It checks distinct claims about the same ten-stage recursive method:

- `RK10.local_order_four`: for a real inner-product space and the stated locally C⁵ nonautonomous field and exact solution, the one-step error is bounded by C h⁵ for sufficiently small nonnegative h.
- `RK10.actual_order_five_obstruction`: the actual scalar step for y′=t⁴, y(0)=0 has error h⁵/1920, ruling out a local O(h⁶) bound.

This verifies local consistency and the fifth-order obstruction, not global convergence or a universal order bound.

## Verify

Use official Lean 4.24.0 and the existing stability package at commit `e75ade91471b57584ee7edbc74dd4cfaa1b900d8` with its exact locked dependencies already built. Then run:

```sh
bash replay-order-delta.sh BASE_DIR
```

The gate verifies the source and dependency revisions and builds the exact unchanged stability module and the two new modules into disposable scratch. It does not download dependencies, invoke Lake, or modify the stability package.
