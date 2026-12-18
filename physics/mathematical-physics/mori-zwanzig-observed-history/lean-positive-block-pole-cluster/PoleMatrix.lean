import PoleOrder
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem matrix_contour_count {F G : ℂ → Matrix I I ℂ} (c : ℂ) {R : ℝ}
    (hR : 0<R)
    (hF : ∀ z∈closedBall c R,∀ i j, AnalyticAt ℂ (fun w => F w i j) z)
    (hG : ∀ z∈closedBall c R,∀ i j, AnalyticAt ℂ (fun w => G w i j) z)
    (hFt : ContinuousOn F (sphere c R)) (hGt : ContinuousOn G (sphere c R))
    (hn : ∀ z∈sphere c R, (F z).det ≠ 0)
    (hsmall : ∀ z∈sphere c R, ‖(F z)⁻¹*(G z-F z)‖<1) :
    zeroCount (fun z => (G z).det) c R = zeroCount (fun z => (F z).det) c R := by
  let X := Icc (0:ℝ) 1
  have hPre : IsPreconnected X := isPreconnected_Icc
  letI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hPre
  let t₀ : X := ⟨0,by norm_num [X]⟩
  let t₁ : X := ⟨1,by norm_num [X]⟩
  let V (t : X) (z : ℂ) := F z + ((t.val:ℝ):ℂ) • (G z-F z)
  have units (t : X) (z : ℂ) (hz : z ∈ sphere c R) : IsUnit (V t z) := by
    let A := (F z)⁻¹*(G z-F z)
    have Ht : ‖((t.val:ℝ):ℂ)‖≤1 := by simpa [abs_of_nonneg t.property.1] using t.property.2
    have HN : ‖-((t.val:ℝ):ℂ) • A‖<1 := by
      rw [norm_smul,norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) Ht).trans_lt (hsmall z hz)
    have H := isUnit_one_sub_of_norm_lt_one HN
    have hf : IsUnit (F z).det := isUnit_iff_ne_zero.mpr (hn z hz)
    have hUF := (Matrix.isUnit_iff_isUnit_det _).mpr hf
    have E : F z * (1 - -((t.val:ℝ):ℂ) • A) = V t z := by
      rw [neg_smul,sub_neg_eq_add,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hf,Matrix.one_mul]
    rw [← E]
    exact hUF.mul H
  have a (t : X) : AnalyticOnNhd ℂ (fun z => (V t z).det) (closedBall c R) := by
    intro z hz
    apply analytic_det_entries
    intro i j
    exact (hF z hz i j).add (analyticAt_const.mul ((hG z hz i j).sub (hF z hz i j)))
  have cv : Continuous (fun (p : X × sphere c R) => (V p.1 p.2.val).det) := by
    apply Continuous.matrix_det
    unfold V
    exact ((continuousOn_iff_continuous_restrict.mp hFt).comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        (((continuousOn_iff_continuous_restrict.mp hGt).comp continuous_snd).sub ((continuousOn_iff_continuous_restrict.mp hFt).comp continuous_snd)))
  have O := contour_count_homotopy_on_sphere (fun t z => (V t z).det) c hR a cv
    (fun t z hz => isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (units t z hz))) t₁ t₀
  simpa [V,t₁,t₀] using O

#print axioms matrix_contour_count
end MZPoleCluster
