import MZFilteredRegularizerDraft
open MeasureTheory Set
open scoped Matrix.Norms.Elementwise FourierTransform ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (MeasureTheory.volume : Measure ℝ)

def regularizedActual (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (ρ δ : ℝ) (f : ℝ → E) (z : ℂ) : E :=
  lineRegularizer δ z • (filteredMatrix (actualG U J z) z ρ).toEuclideanLin (vectorLaplace f z)

set_option maxHeartbeats 600000 in
theorem regularized_actual_causal
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v)
    (ρ δ a b B : ℝ) (hρ : 0<ρ) (hδ : 0<δ) (hb : 0<b) (hab : b<a) (hB : 0≤B)
    (f : ℝ → E) (hc : ContinuousOn f (Ioi 0)) (hcap : ∀ t>0, ‖f t‖≤B)
    (hline : MemLp (fun ξ : ℝ => vectorLaplace f (linePoint a ξ)) 2 volume) :
    ∃ (r : ℝ → E) (p : L2), Continuous r ∧ (∀ t≤0, r t=0) ∧ Causal p ∧
      (∀ᵐ t : ℝ ∂volume, p t=weightedHalf a r t) ∧
      (∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 p) ξ = regularizedActual U J ρ δ f (linePoint a ξ)) ∧
      (∀ z,b<z.re → vectorLaplace r z=regularizedActual U J ρ δ f z) := by
  let W := regularizedActual U J ρ δ f
  have hWa (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ W z :=
    (lineRegularizer_analytic δ z hδ hz.le).smul <|
      matrix_action_analytic (filtered_actual_analytic U J hU hUc hUs hU0 ρ hρ hz)
        (vectorLaplace_analytic_actual f B hB hc hcap hz)
  have htail (z : ℂ) (hz : b≤z.re) :
      ‖W z‖≤(δ⁻¹^4*(1/ρ)*(B/b))/‖z‖^4 := by
    have hz0 : 0<z.re := hb.trans_le hz
    change ‖regularizedActual U J ρ δ f z‖ ≤ _
    rw [regularizedActual,norm_smul]
    have hp := filtered_action_bound U J hU hUc hUs hU0 z hz0 ρ hρ (vectorLaplace f z)
    have hv := (vectorLaplace_bound f B hc hcap z hz0).trans (div_le_div_of_nonneg_left hB hb hz)
    calc
      _ ≤ (δ⁻¹^4/‖z‖^4)*((1/ρ)*(B/b)) := mul_le_mul
        (lineRegularizer_norm_tail δ z hδ hz0)
        (hp.trans (mul_le_mul_of_nonneg_left hv (by positivity))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have ha : 0<a := hb.trans hab
  have hWl : Continuous (fun ξ : ℝ => W (linePoint a ξ)) :=
    continuous_iff_continuousAt.mpr fun ξ =>
      (hWa _ (by simpa using ha)).continuousAt.comp (continuous_linePoint a).continuousAt
  have hfreq (ξ : ℝ) : ‖W (linePoint a ξ)‖≤(1/ρ)*‖vectorLaplace f (linePoint a ξ)‖ := by
    let z := linePoint a ξ
    have hz : 0<z.re := by simpa [z] using ha
    change ‖regularizedActual U J ρ δ f z‖≤_
    rw [regularizedActual,norm_smul]
    calc
      _ ≤ 1*‖(filteredMatrix (actualG U J z) z ρ).toEuclideanLin (vectorLaplace f z)‖ :=
        mul_le_mul_of_nonneg_right (lineRegularizer_norm_le_one δ z hδ hz.le) (norm_nonneg _)
      _ ≤ _ := by simpa using filtered_action_bound U J hU hUc hUs hU0 z hz ρ hρ (vectorLaplace f z)
  have hWl₂ := hline.of_le_mul hWl.aestronglyMeasurable (Filter.Eventually.of_forall hfreq)
  obtain ⟨r,p,hr,h0,hp,hpa,hLa⟩ := actual_weighted_contour_inverse W a b
    (δ⁻¹^4*(1/ρ)*(B/b)) 0 hab (by positivity) (fun z hz _ => htail z hz)
    (fun z hz => hWa z (hb.trans_le hz)) hWl₂
  refine ⟨r,p,hr,h0,?_,hp,hpa,hLa⟩
  filter_upwards [hp] with t ht hn
  rw [ht,weightedHalf,indicator_of_notMem (show t ∉ Ioi (0:ℝ) from not_lt.mpr hn.le)]

#print axioms regularized_actual_causal
end MZResidue
