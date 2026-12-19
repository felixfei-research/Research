# One-sided derivatives at the two-electron critical charge

This supplement formalizes the endpoint-differentiability clause in [Quasimodes and endpoint derivatives](https://github.com/felixfei-research/Research/blob/f0657509db04b00d0374c2af9c4bdb34666e8c79/physics/mathematical-physics/two-electron-critical-charge-bound-branch/proof.md#quasimodes-and-endpoint-derivatives). The physical bound-side function is E(g_c−ε)+1/2. It is one-sided C∞ and its j-th endpoint derivative in ε is j!e_j for j>0, with value zero at ε=0.

The proof extends the exact finite residual to the complex common domain. A sandwiched Neumann estimate and circle integral control the physical Riesz projection by O(|z−ε|/ε); its rank, overlap, and first-moment action then give the complex eigenvalue error for each fixed truncation order. A Cauchy estimate on a disk of radius proportional to ε gives the corresponding derivative error. The real limits are shown to be the actual successive one-sided derivatives, not only coefficients of a value expansion.

The supplied spectral inputs are the physical threshold vector and projected recursion on the common complex domain, the real bound eigenline and its overlap, the baseline sandwiched Coulomb resolvent bound on the real spectral contour, and the standard Riesz contour analyticity and algebra for that form-resolvent family. The pointwise common-domain resolvent identity and real branch inclusion are explicit. No complex eigenvalue approximation, endpoint regularity, or small-radius projection closeness is supplied. The proof chooses a smaller uniform proportional disk radius. It does not construct the Coulomb Hamiltonian, prove the physical spectral gap, or continue the branch through the threshold.

## Replay

Use Lean 4.24.0 with a built Mathlib checkout at the commit in mathlib-revision. Set MATHLIB_ROOT and run ./verify. The runner reads the unchanged public QuasimodeResidual.lean from the adjacent lean directory (or QUASIMODE_REFERENCE_DIR) and checks its Git blob ID before compiling. LEAN_PACKAGES_DIR optionally selects an existing package cache. The runner uses a fresh temporary build directory.
