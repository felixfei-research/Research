import SevenVertexGram
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Compactness.Compact

namespace ChenDokovic
open Polynomial Filter
open scoped BigOperators Topology

/-- Dual coefficient coordinates on the fourth symmetric power. Nonzero
binomial normalization factors are absorbed into the choice of basis. -/
abbrev FourthDual := Fin 5 → ℂ

noncomputable def coeffPoly (v : FourthDual) : Polynomial ℂ :=
  ∑ j : Fin 5, monomial j.val (v j)

theorem coeffPoly_coeff (v : FourthDual) (j : Fin 5) :
    (coeffPoly v).coeff j.val = v j := by
  simp only [coeffPoly,finset_sum_coeff,coeff_monomial,Fin.val_inj]
  simp

theorem coeffPoly_degree (v : FourthDual) : (coeffPoly v).natDegree ≤ 4 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

noncomputable def baseQuadratic (v : FourthDual) : ℝ := gramForm (coeffPoly v)

theorem baseQuadratic_pos (v : FourthDual) (hv : v ≠ 0) : 0 < baseQuadratic v := by
  apply sevenVertexGram_pos _ (coeffPoly_degree v)
  intro h
  apply hv
  funext j
  rw [← coeffPoly_coeff v j,h,coeff_zero]
  rfl

private theorem coeffPoly_eval (v : FourthDual) (z : ℂ) :
    (coeffPoly v).eval z = ∑ j : Fin 5, v j * z ^ j.val := by
  simp [coeffPoly,eval_finset_sum]

theorem baseQuadratic_continuous : Continuous baseQuadratic := by
  unfold baseQuadratic gramForm
  simp_rw [coeffPoly_eval]
  exact continuous_finset_sum _ fun i _ => continuous_const.mul
    (Complex.continuous_normSq.comp
      (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const))

theorem baseQuadratic_homogeneous (r : ℝ) (v : FourthDual) :
    baseQuadratic (r • v) = r^2 * baseQuadratic v := by
  unfold baseQuadratic gramForm
  simp_rw [coeffPoly_eval]
  have he (i : Fin 7) :
    (∑ j : Fin 5, (r • v) j * qubitChart i ^ j.val) =
        (r : ℂ) * (∑ j : Fin 5, v j * qubitChart i ^ j.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,Complex.real_smul]
    ring
  simp_rw [he,Complex.normSq_mul,Complex.normSq_ofReal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A quantitative perturbation can be arbitrary as long as it is a continuous
quadratic form in these actual coordinates. The conclusion is simultaneous
positivity on all fourth-power coordinates, not pointwise positivity for
individual test vectors with a parameter depending on the vector. -/
theorem positive_near_sevenMoment (D : FourthDual → ℝ) (hD : Continuous D)
    (hhom : ∀ (r : ℝ) (v : FourthDual), D (r • v) = r^2*D v) :
    ∀ᶠ eta : ℝ in 𝓝 0, ∀ v : FourthDual, v ≠ 0 →
      0 < baseQuadratic v + eta*D v := by
  let K := Metric.sphere (0 : FourthDual) 1
  have hjoint : Continuous (fun t : ℝ × FourthDual => baseQuadratic t.2 + t.1 * D t.2) :=
    (baseQuadratic_continuous.comp continuous_snd).add
      (continuous_fst.mul (hD.comp continuous_snd))
  have hk : IsCompact K := isCompact_sphere _ _
  have hloc : ∀ v ∈ K, ∀ᶠ t : ℝ × FourthDual in 𝓝 ((0 : ℝ),v),
      0 < baseQuadratic t.2 + t.1*D t.2 := by
    intro v hv
    have hv0 : v ≠ 0 := by
      intro he
      have : dist v 0 = (1 : ℝ) := hv
      simp [he] at this
    exact continuousAt_const.eventually_lt (hjoint.continuousAt (x := (0,v))) (by
      simpa using baseQuadratic_pos v hv0)
  filter_upwards [hk.eventually_forall_of_forall_eventually (P := fun t v => 0 < baseQuadratic v + t*D v) hloc] with eta h etaV hv
  have hn : 0 < ‖etaV‖ := norm_pos_iff.mpr hv
  have hmem : ‖etaV‖⁻¹ • etaV ∈ K := by
    change dist (‖etaV‖⁻¹ • etaV) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hpos := h _ hmem
  rw [baseQuadratic_homogeneous,hhom] at hpos
  have he : 0 < (‖etaV‖⁻¹)^2 * (baseQuadratic etaV + eta*D etaV) := by
    convert hpos using 1 <;> ring
  exact pos_of_mul_pos_right he (sq_nonneg _)

#print axioms baseQuadratic_pos
#print axioms positive_near_sevenMoment
end ChenDokovic
