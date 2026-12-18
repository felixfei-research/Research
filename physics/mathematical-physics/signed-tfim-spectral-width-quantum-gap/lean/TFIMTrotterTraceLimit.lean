import TFIMLieTrotter
import TFIMMatrixGibbsTrace

namespace SignedTFIM
open Filter
open scoped Matrix BigOperators Topology Matrix.Norms.Operator

noncomputable def transverseGenerator {N : Type*} [Fintype N] [DecidableEq N]
    (B : N → ℝ) : Matrix (N → Bool) (N → Bool) ℝ :=
  fun x y => ∑ i, if flipSite i x=y then B i else 0

noncomputable def spatialGenerator {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h : N → ℝ) : Matrix (N → Bool) (N → Bool) ℝ :=
  Matrix.diagonal fun x => (∑ i, h i*spinZ x i)+1/2*(∑ i, ∑ j, J i j*spinZ x i*spinZ x j)

theorem transverse_add_spatial {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (h B : N → ℝ) (E : ℝ) :
    transverseGenerator B+(spatialGenerator J h+E • (1 : Matrix (N → Bool) (N → Bool) ℝ)) =
      -(tfimMatrix J h B-E • (1 : Matrix (N → Bool) (N → Bool) ℝ)) := by
  ext x y
  by_cases he : x=y
  · subst y
    simp [tfimMatrix,transverseGenerator,spatialGenerator]
    ring
  · simp [tfimMatrix,transverseGenerator,spatialGenerator,Matrix.diagonal_apply_ne _ he,Matrix.one_apply_ne he,he]

noncomputable def matrixTrotterStep {σ : Type*} [Fintype σ] [DecidableEq σ]
    (X Y : Matrix σ σ ℝ) (u : ℝ) :=
  NormedSpace.exp ℝ (u • X)*NormedSpace.exp ℝ (u • Y)

noncomputable def trotterTraceCovariance {σ : Type*} [Fintype σ] [DecidableEq σ]
    (X Y : Matrix σ σ ℝ) (f : σ → ℝ) (u : ℝ) (m n : ℕ) :=
  let P := matrixTrotterStep X Y u
  let F := Matrix.diagonal f
  let Z := (P^(m+n)).trace
  (P^m*F*P^n*F).trace/Z-((P^(m+n)*F).trace/Z)^2

theorem matrix_trace_continuous {σ : Type*} [Fintype σ] [DecidableEq σ] :
    Continuous (Matrix.trace : Matrix σ σ ℝ → ℝ) := by
  unfold Matrix.trace
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp (continuous_apply i)

theorem trace_exp_neg_smul_pos {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (A : Matrix σ σ ℝ) (ha : A.IsHermitian) (β : ℝ) :
    0 < (NormedSpace.exp ℝ (-β • A)).trace := by
  rw [matrixHeatKernel_spectral A ha β]
  let U : Matrix σ σ ℝ := ha.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp ha.eigenvectorUnitary.property
  change 0 < (orthogonalConj U (Matrix.diagonal fun i => Real.exp (-(ha.eigenvalues i)*β))).trace
  rw [orthogonalConj_trace _ _ hU]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem matrixTrotter_trace_insertions_limit {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (A X Y : Matrix σ σ ℝ) (ha : A.IsHermitian) (E : ℝ) (hXY : X+Y=-(A-E • 1))
    (f : σ → ℝ) {q : Filter ι} (u : ι → ℝ) (m n : ι → ℕ) (t β : ℝ)
    (hu : Tendsto u q (𝓝[>] (0:ℝ))) (hm : Tendsto (fun i => (m i:ℝ)*u i) q (𝓝 (β-t)))
    (hn : Tendsto (fun i => (n i:ℝ)*u i) q (𝓝 t)) :
    Tendsto (fun i => trotterTraceCovariance X Y f (u i) (m i) (n i)) q
      (𝓝 (matrixConnectedGibbs A E f t β)) := by
  let K := fun v : ℝ => NormedSpace.exp ℝ ((-v) • (A-E • (1 : Matrix σ σ ℝ)))
  have hSum : Tendsto (fun i => ((m i+n i : ℕ):ℝ)*u i) q (𝓝 β) := by
    simpa [Nat.cast_add,add_mul] using hm.add hn
  have H (k : ι → ℕ) (s : ℝ) (hs : Tendsto (fun i => (k i:ℝ)*u i) q (𝓝 s)) :
      Tendsto (fun i => (matrixTrotterStep X Y (u i))^k i) q (𝓝 (K s)) := by
    simpa only [matrixTrotterStep,K,hXY,smul_neg,neg_smul] using lieTrotterBanach_variableMesh X Y u k s hu hs
  let tr := matrix_trace_continuous (σ := σ)
  have hZ := tr.continuousAt.tendsto.comp (H (fun i => m i+n i) β hSum)
  have hE : (E • (1 : Matrix σ σ ℝ)).IsHermitian := by
    rw [Matrix.smul_one_eq_diagonal]
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    change star (fun _ : σ => E) = (fun _ => E)
    funext i
    exact star_trivial E
  have hKE : (A - E • (1 : Matrix σ σ ℝ)).IsHermitian := ha.sub hE
  have hZ0 : (K β).trace ≠ 0 := (trace_exp_neg_smul_pos _ hKE β).ne'
  let hf := tendsto_const_nhds (x := Matrix.diagonal f) (f := q)
  have h1 := tr.continuousAt.tendsto.comp (((H m (β-t) hm).mul hf).mul (H n t hn) |>.mul hf)
  have h2 := tr.continuousAt.tendsto.comp ((H (fun i => m i+n i) β hSum).mul hf)
  simpa only [trotterTraceCovariance,K,matrixConnectedGibbs] using (h1.div hZ hZ0).sub ((h2.div hZ hZ0).pow 2)

#print axioms matrixTrotter_trace_insertions_limit
end SignedTFIM
