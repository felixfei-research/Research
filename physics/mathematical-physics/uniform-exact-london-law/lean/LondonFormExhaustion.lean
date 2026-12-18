import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

open scoped RealInnerProductSpace
open Filter

namespace UniformLondon

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quantitative exhaustion for a shifted coercive form: the local weak solution
on a closed energy subspace differs from the orthogonal energy projection only
by the norm of the small bounded perturbation. No eigenbasis is involved. -/
theorem shifted_form_local_projection
    (S : Submodule ℝ V) [S.HasOrthogonalProjection]
    (B : V →L[ℝ] V) (x y : V) {ε : ℝ} (hε : ‖B‖ ≤ ε) (hsmall : ε < 1)
    (hy : y ∈ S)
    (hweak : ∀ v ∈ S, ⟪y,v⟫ - ⟪B y,v⟫ = ⟪x,v⟫) :
    ‖y - S.starProjection x‖ ≤ (ε/(1-ε))*‖x‖ := by
  let p := S.starProjection x
  let e := y-p
  have he : e ∈ S := S.sub_mem hy (S.starProjection_apply_mem x)
  have hε₀ : 0 ≤ ε := (norm_nonneg B).trans hε
  have hpx : ⟪p,e⟫ = ⟪x,e⟫ := by
    have hh := Submodule.starProjection_inner_eq_zero (K := S) x e he
    change ⟪x-p,e⟫ = 0 at hh
    rw [inner_sub_left,sub_eq_zero] at hh
    exact hh.symm
  have hEe : ‖e‖^2 = ⟪B y,e⟫ := by
    rw [← real_inner_self_eq_norm_sq, show e = y-p by rfl, inner_sub_left]
    change ⟪y,e⟫ - ⟪p,e⟫ = ⟪B y,e⟫
    rw [hpx]
    linarith only [hweak e he]
  have hCS : ⟪B y,e⟫ ≤ (ε*‖y‖)*‖e‖ := calc
    _ ≤ |⟪B y,e⟫| := le_abs_self _
    _ ≤ ‖B y‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))) (norm_nonneg _)
  have hnorm : ‖e‖ ≤ ε*‖y‖ := by
    by_cases hn : ‖e‖ = 0
    · rw [hn]; positivity
    · have hp : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      exact (mul_le_mul_iff_left₀ hp).1 (by nlinarith only [hEe,hCS])
  have hy' : ‖y‖ ≤ ε*‖y‖+‖x‖ := calc
    _ = ‖e+p‖ := by rw [show e+p = y by dsimp only [e]; abel]
    _ ≤ ‖e‖+‖p‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hnorm (S.norm_starProjection_apply_le x)
  have hyBound : ‖y‖ ≤ ‖x‖/(1-ε) := by
    apply (le_div_iff₀ (by linarith)).2
    linarith
  change ‖e‖ ≤ _
  exact hnorm.trans (by simpa only [div_eq_mul_inv, mul_assoc, mul_comm (‖x‖) ((1-ε)⁻¹)]
    using mul_le_mul_of_nonneg_left hyBound hε₀)

/-- Energy-space projection converges when every sufficiently large subspace
contains a sequence approximating the target. This lemma is for variational
Dirichlet exhaustion, not an assertion of a discrete spectrum in full space. -/
theorem energy_projection_tendsto
    (S : ℕ → Submodule ℝ V) [∀ n, (S n).HasOrthogonalProjection]
    (x : V) (w : ℕ → V) (hw : ∀ n, w n ∈ S n)
    (hApprox : Tendsto w atTop (nhds x)) :
    Tendsto (fun n => (S n).starProjection x) atTop (nhds x) := by
  rw [Metric.tendsto_nhds] at hApprox ⊢
  intro ε hε
  filter_upwards [hApprox ε hε] with n hn
  rw [dist_comm,dist_eq_norm]
  have hmin : ‖x - (S n).starProjection x‖ ≤ ‖x-w n‖ := by
    rw [Submodule.starProjection_minimal]
    have hb : BddBelow (Set.range fun v : S n => ‖x-(v : V)‖) := ⟨0, by
      rintro z ⟨v,rfl⟩
      exact norm_nonneg _⟩
    exact ciInf_le hb ⟨w n,hw n⟩
  rw [dist_comm,dist_eq_norm] at hn
  exact hmin.trans_lt hn

/-- Close the strong variational exhaustion step even when the limiting
operator has continuous spectrum. The concrete physical prerequisites are
a common odd-sector energy form, density of local compactly supported tests,
and a uniformly vanishing form perturbation. -/
theorem shifted_form_strong_exhaustion
    (S : ℕ → Submodule ℝ V) [∀ n, (S n).HasOrthogonalProjection]
    (x : V) (w y : ℕ → V) (hw : ∀ n, w n ∈ S n) (hy : ∀ n, y n ∈ S n)
    (hApprox : Tendsto w atTop (nhds x))
    (B : ℕ → V →L[ℝ] V) (ε : ℕ → ℝ)
    (hε : ∀ n, ‖B n‖ ≤ ε n) (hsmall : ∀ n, ε n < 1)
    (ht : Tendsto ε atTop (nhds 0))
    (hweak : ∀ n v, v ∈ S n → ⟪y n,v⟫ - ⟪B n (y n),v⟫ = ⟪x,v⟫)
    (I : V →L[ℝ] H) :
    Tendsto (fun n => I (y n)) atTop (nhds (I x)) := by
  have hp := energy_projection_tendsto S x w hw hApprox
  have herror : Tendsto (fun n => ‖y n-(S n).starProjection x‖) atTop (nhds 0) := by
    have hs : Tendsto (fun n => ε n/(1-ε n)*‖x‖) atTop (nhds 0) := by
      simpa using (ht.div (tendsto_const_nhds.sub ht) (by norm_num)).mul_const ‖x‖
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      shifted_form_local_projection (S n) (B n) x (y n) (hε n) (hsmall n) (hy n) (hweak n)) hs
  have hv : Tendsto (fun n => y n-(S n).starProjection x) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 herror
  have hh : Tendsto y atTop (nhds x) := by
    simpa using hv.add hp
  exact I.continuous.continuousAt.tendsto.comp hh


/-- Lift bounded L² shell perturbations to the coercive energy space using
the inclusion adjoint. The conclusion is strong convergence on the *physical*
Hilbert-space source. The local subspace density and weak equations stay explicit. -/
theorem shifted_form_strong_resolvent_tendsto
    [CompleteSpace V] [CompleteSpace H] (I : V →L[ℝ] H) (u : H)
    (S : ℕ → Submodule ℝ V) [∀ n, (S n).HasOrthogonalProjection]
    (w y : ℕ → V) (hw : ∀ n, w n ∈ S n) (hy : ∀ n, y n ∈ S n)
    (hApprox : Tendsto w atTop (nhds (I.adjoint u)))
    (W : ℕ → H →L[ℝ] H) (hW : Tendsto (fun n => ‖W n‖) atTop (nhds 0))
    (hsmall : ∀ n, ‖I‖^2*‖W n‖ < 1)
    (hweak : ∀ n v, v ∈ S n → ⟪y n,v⟫ - ⟪W n (I (y n)), I v⟫ = ⟪u, I v⟫) :
    Tendsto (fun n => I (y n)) atTop (nhds (I (I.adjoint u))) := by
  let B n := I.adjoint.comp ((W n).comp I)
  have hB (n : ℕ) : ‖B n‖ ≤ ‖I‖^2*‖W n‖ := calc
    _ ≤ ‖I.adjoint‖ * ‖(W n).comp I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖I.adjoint‖ * (‖W n‖ * ‖I‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
  have ht : Tendsto (fun n => ‖I‖^2*‖W n‖) atTop (nhds 0) := by
    simpa using hW.const_mul (‖I‖^2)
  refine shifted_form_strong_exhaustion S (I.adjoint u) w y hw hy hApprox B
    (fun n => ‖I‖^2*‖W n‖) hB hsmall ht ?_ I
  intro n v hv
  change ⟪y n,v⟫ - ⟪I.adjoint (W n (I (y n))),v⟫ = ⟪I.adjoint u,v⟫
  rw [I.adjoint_inner_left, I.adjoint_inner_left]
  exact hweak n v hv

end UniformLondon

#print axioms UniformLondon.shifted_form_local_projection
#print axioms UniformLondon.shifted_form_strong_exhaustion

#print axioms UniformLondon.shifted_form_strong_resolvent_tendsto
