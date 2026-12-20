# Exact arithmetic certificates

The accompanying manuscript is "No intermediate periodic stack near the Lennard–Jones HCP–FCC transition" by Felix Dongting Fei. The theorem applies only to the untruncated 12–6 potential, reduced pressure in [878,879], and arbitrary finite-period triangular ABC stacks with positive, independently variable layer gaps and a freely optimized common in-plane lattice spacing.

From the manuscript directory run `sh certificate/replay.sh`. It needs Python 3, a C++17 compiler with signed 128-bit integers (for example GCC or Clang), and a POSIX shell. No third-party Python module, external data, network access, or repository access is required. Use `CXX=clang++ sh certificate/replay.sh` to choose the compiler. Assertions must remain enabled. The Python programs use exact rational and integer arithmetic for their comparisons; decimal display is not part of the assertions. The two C++ programs use outward integer enclosures.

## Source-to-proof map

| Source(s) | Manuscript assertion |
| --- | --- |
| `stillinger-global-a-coarse-verifier.py` | FCC trial and the two coercive exterior tails; the replay additionally asserts the rational trial upper bound is strictly below 471.519994. |
| `stillinger-two-scale-pockets-verifier.py`, `stillinger-cycle-averaging-a-slabs-verifier.py` | Closed rectangles in the coarse scalar localization table. |
| `stillinger-high-a-packing-tail-verifier.py` | High-scale force caps, packing bound, and horizontal/axial omitted interactions. |
| `stillinger-high-a-block-verifier.cpp`, `stillinger-high-a-block-replay.py` | All six allowed local block flag cases and 120 plus 220 closed high-scale panels. |
| `stillinger-low-a-gap-verifier.py`, `stillinger-low-a-derivative-bounds.py` | Physical gap localization, nearest-plane curvature, cut force and tilt sensitivity, and omitted tails. |
| `stillinger-low-a-tilted-virial-verifier.cpp` | Tilted virial signs uniform in every pressure and motif over the two closed outer low-scale intervals. |
| `stillinger-gap-global-given-a-verifier.py` | Relative gap localization in the final common-spacing interval. |
| `stillinger-relaxation-box-rational-certificate.py` | Pure root brackets, Hessian bounds, motif wall coefficient, and worst allowed relaxation decrease. |

Expected output includes the exact FCC upper test, 120 and 220 high-scale panels with 791670 and 3571224 accepted boxes, and 15 and 16 low-scale panels with signed integer margins 178999133781 and 300263704488 (scale 10^12). The relative boxed comparison asserts a remaining coefficient strictly greater than 9.5e-7. The shell replay creates compiled binaries and the one Python import alias in a temporary directory and removes them afterward.

The theorem is a comparison in the stated layered class. The certificate files do not assert unrestricted three-dimensional crystallization, isolated-wall energy, or the location or uniqueness of a pure-branch crossing.
