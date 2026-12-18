import MZFilteredLineBoundDraft
import MZStripSubtract

open Matrix Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

theorem actualG_analytic_right_entries (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    {z : ℂ} (hz : 0<z.re) (i j : I) :
    AnalyticAt ℂ (fun w => actualG U J w i j) z := by
  have hFC : ContinuousOn (compressedEntry U J i j) (Ioi 0) := by
    unfold compressedEntry
    exact continuousOn_const.inner ((hcont (J (e j))).mono Ioi_subset_Ici_self)
  have hd (t : ℝ) (ht : 0<t) : ‖compressedEntry U J i j t‖≤ 1*Real.exp (-(0:ℝ)*t) := by
    unfold compressedEntry
    calc
      _ ≤ ‖J (e i)‖*‖U t (J (e j))‖ := norm_inner_le_norm _ _
      _ ≤ ‖J (e i)‖*‖J (e j)‖ := mul_le_mul_of_nonneg_left (hc t ht.le _) (norm_nonneg _)
      _ = _ := by simp [e]
  exact laplace_analytic_halfplane (compressedEntry U J i j) 1 0 hFC zero_le_one hd z
    (by simpa using hz)

theorem filtered_actual_analytic (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) {z : ℂ} (hz : 0<z.re) :
    AnalyticAt ℂ (fun w => filteredMatrix (actualG U J w) w ρ) z := by
  have he := actualG_analytic_right_entries U J hcont hc hz
  have hd := actualG_right_invertible U J hcont hc hu h0 z hz
  have hstrong := actualG_strong_real U J hcont hc hu h0 z hz
  unfold filteredMatrix
  apply analytic_actual_inverse _ (shiftedInvMatrix_det_ne (actualG U J z) z ρ hρ hd hstrong)
  have hi := analytic_actual_inverse he hd
  intro i j
  have hij := (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hi i)) j
  change AnalyticAt ℂ (fun w => ((actualG U J w)⁻¹) i j+((ρ:ℂ)-w)*(1:M) i j) z
  exact hij.add ((analyticAt_const.sub analyticAt_id).mul analyticAt_const)

#print axioms filtered_actual_analytic
end MZResidue
