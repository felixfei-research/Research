import MZFilteredL2DominatedDraft

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

set_option maxHeartbeats 900000 in
theorem filtered_actual_causal_for_bounded_continuous_input
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v)
    (ρ a B : ℝ) (hρ : 0<ρ) (ha : 0<a) (hB : 0≤B)
    (f : ℝ → E) (hc : ContinuousOn f (Ioi 0)) (hcap : ∀ t>0, ‖f t‖≤B)
    (hline : MemLp (fun ξ : ℝ => vectorLaplace f (linePoint a ξ)) 2 volume) :
    ∃ p : L2, Causal p ∧
      (∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 p) ξ =
        (filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          (vectorLaplace f (linePoint a ξ))) := by
  let L := MZVectorLine.FourierL2 (I:=I)
  let g : ℝ → E := fun ξ => vectorLaplace f (linePoint a ξ)
  let w : ℝ → E := fun ξ =>
    (filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin (g ξ)
  have hwc : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro ξ
    have hz : 0<(linePoint a ξ).re := by simpa
    exact (matrix_action_analytic (filtered_actual_analytic U J hU hUc hUs hU0 ρ hρ hz)
      (vectorLaplace_analytic_actual f B hB hc hcap hz)).continuousAt.comp
      (continuous_linePoint a).continuousAt
  have hw_bound (ξ : ℝ) : ‖w ξ‖≤(1/ρ)*‖g ξ‖ :=
    filtered_action_bound U J hU hUc hUs hU0 (linePoint a ξ) (by simpa) ρ hρ (g ξ)
  have hw : MemLp w 2 volume := hline.of_le_mul hwc.aestronglyMeasurable
    (Filter.Eventually.of_forall hw_bound)
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  let W : ℕ → ℝ → E := fun n ξ => lineRegularizer (δ n) (linePoint a ξ) • w ξ
  have hW (n : ℕ) : MemLp (W n) 2 volume := by
    have hC : Continuous (fun ξ => lineRegularizer (δ n) (linePoint a ξ)) := by
      apply continuous_iff_continuousAt.mpr
      intro ξ
      exact (lineRegularizer_analytic _ _ (hδ n) (by simpa using ha.le)).continuousAt.comp
        (continuous_linePoint a).continuousAt
    apply hw.of_le_mul (c := 1) (hC.smul hwc).aestronglyMeasurable
    filter_upwards [] with ξ
    change ‖lineRegularizer (δ n) (linePoint a ξ) • w ξ‖ ≤ (1:ℝ)*‖w ξ‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (lineRegularizer_norm_le_one (δ n) (linePoint a ξ) (hδ n) (by simpa using ha.le)) (norm_nonneg _)
  have hWp (n : ℕ) : Causal (L.symm ((hW n).toLp (W n))) := by
    obtain ⟨r,p,hr,hz,hca,hp,he,_⟩ := regularized_actual_causal U J hU hUc hUs hU0
      ρ (δ n) a (a/2) B hρ (hδ n) (by linarith) (by linarith) hB f hc hcap hline
    have hp : L p = (hW n).toLp (W n) := by
      apply Lp.ext
      filter_upwards [he, (hW n).coeFn_toLp] with ξ h1 h2
      rw [h1,h2]
      rfl
    simpa only [← hp, LinearIsometryEquiv.symm_apply_apply] using hca
  have hd : Tendsto (fun n => (hW n).toLp (W n)) atTop (𝓝 (hw.toLp w)) := by
    apply lp_ae_dominated_sequence w W hw hW (fun ξ => 4*‖w ξ‖^2)
    · exact ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw).const_mul _
    · intro n
      filter_upwards [] with ξ
      have hWn : ‖W n ξ‖≤‖w ξ‖ := by
        dsimp only [W]
        rw [norm_smul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (lineRegularizer_norm_le_one (δ n) (linePoint a ξ) (hδ n) (by simpa using ha.le)) (norm_nonneg (w ξ))
      have he := (norm_sub_le (W n ξ) (w ξ)).trans (add_le_add_right hWn _)
      have hb := pow_le_pow_left₀ (norm_nonneg _) he 2
      exact hb.trans_eq (by ring)
    · filter_upwards [] with ξ
      let z := linePoint a ξ
      have hd₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hC : ContinuousAt (fun d : ℝ => lineRegularizer d z) 0 := by
        unfold lineRegularizer
        apply ContinuousAt.pow
        exact (show ContinuousAt (fun d : ℝ => (1:ℂ)+(d:ℂ)*z) 0 by fun_prop).inv₀ (by simp)
      have ht := (hC.tendsto.comp hd₀).smul (tendsto_const_nhds (x:=w ξ))
      simpa [Function.comp_apply,lineRegularizer,W,z] using ht
  let p : L2 := L.symm (hw.toLp w)
  have hcausal : Causal p := (@isClosed_causal E _).mem_of_tendsto
    (L.symm.continuous.continuousAt.tendsto.comp hd) (Filter.Eventually.of_forall hWp)
  refine ⟨p,hcausal,?_⟩
  change ∀ᵐ ξ : ℝ ∂volume, L (L.symm (hw.toLp w)) ξ = w ξ
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hw.coeFn_toLp

#print axioms filtered_actual_causal_for_bounded_continuous_input
end MZResidue
