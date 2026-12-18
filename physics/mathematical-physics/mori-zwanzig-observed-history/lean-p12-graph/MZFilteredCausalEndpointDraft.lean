import MZFilteredLineOperatorDraft
import MZFilteredCausalCoreDenseDraft

open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix.Norms.Elementwise FourierTransform SchwartzMap
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem causal_positiveCore_closure (f : L2) (hf : Causal f) :
    f ∈ closure (positiveCompactCore (I:=I)) := by
  let R : L2 → L2 := restrictL2 (Ioi 0) measurableSet_Ioi
  have hC : IsClosed {f | R f ∈ closure (positiveCompactCore (I:=I))} :=
    isClosed_closure.preimage (@restrictL2_lipschitz E _ (Ioi 0) measurableSet_Ioi).continuous
  have hRf : R f ∈ closure (positiveCompactCore (I:=I)) :=
    (@MZVectorLine.schwartz_toLp_dense E _ _ _).induction_on f hC
      (fun s => restrict_schwartz_in_positive_closure s)
  have he : R f=f := by
    apply Lp.ext
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simpa using (measure_singleton (0:ℝ) : volume {0} = 0)
    filter_upwards [restrictL2_ae (Ioi 0) measurableSet_Ioi f, hf, hn] with x hx hz h0
    rw [hx]
    rcases h0.lt_or_gt with h | h
    · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from not_lt.mpr h.le),hz h]
    · exact indicator_of_mem h _
  rwa [he] at hRf

set_option maxHeartbeats 900000 in
theorem actual_filteredLineMap_causal
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v) (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)
    (f : L2) (hf : Causal f) :
    Causal (filteredLineMap U J hU hUc hUs hU0 a ρ ha hρ f) := by
  let T : L2 → L2 := filteredLineMap U J hU hUc hUs hU0 a ρ ha hρ
  have hClosed : IsClosed {f | Causal (T f)} :=
    (@isClosed_causal E _).preimage (filteredLineMap_lipschitz U J hU hUc hUs hU0 a ρ ha hρ).continuous
  have hsub : positiveCompactCore (I:=I) ⊆ {f | Causal (T f)} := by
    rintro x ⟨g,hgc,hg0,rfl⟩
    let b : ℝ → E := fun t => Real.exp (a*t) • g t
    have hb : Continuous b := ((continuous_const.mul continuous_id).rexp).smul g.continuous
    have hbc : HasCompactSupport b := hgc.smul_left (f:=fun t => Real.exp (a*t))
    obtain ⟨B,hB⟩ := hbc.exists_bound_of_continuous hb
    have hB0 : 0≤B := (norm_nonneg (b 0)).trans (hB 0)
    have he : weightedHalf a b = g := by
      funext t
      by_cases ht : t∈Ioi (0:ℝ)
      · rw [weightedHalf,indicator_of_mem ht]
        change Real.exp (-a*t) • (Real.exp (a*t) • g t)=_
        rw [smul_smul, ← Real.exp_add, show -a*t+a*t=0 by ring, Real.exp_zero,one_smul]
      · rw [weightedHalf,indicator_of_notMem ht, hg0 _ (le_of_not_gt ht)]
    have hFourier :
        (fun ξ : ℝ => vectorLaplace b (linePoint a ξ)) =
          (SchwartzMap.fourierTransformCLM ℂ g : ℝ → E) := by
      funext ξ
      rw [← weightedHalf_fourier_eq_vectorLaplace,he]
      rfl
    have hline : MemLp (fun ξ : ℝ => vectorLaplace b (linePoint a ξ)) 2 volume := by
      rw [hFourier]
      exact (SchwartzMap.fourierTransformCLM ℂ g).memLp 2 volume
    obtain ⟨r,hr,heq⟩ := filtered_actual_causal_for_bounded_continuous_input U J hU hUc hUs hU0 ρ a B
      hρ ha hB0 b hb.continuousOn (fun t _ => hB t) hline
    have hR : r = T (g.toLp 2 volume) := by
      apply filteredLineMap_unique U J hU hUc hUs hU0 a ρ ha hρ
      rw [MZVectorLine.FourierL2_apply_test g]
      filter_upwards [heq,((SchwartzMap.fourierTransformCLM ℂ g).memLp 2 (volume : Measure ℝ)).coeFn_toLp] with ξ h1 h2
      change ((SchwartzMap.fourierTransformCLM ℂ g).toLp 2 volume) ξ =
        (SchwartzMap.fourierTransformCLM ℂ g) ξ at h2
      rw [h1,h2, ← congrFun hFourier ξ]
    change Causal (T (g.toLp 2 volume))
    rw [← hR]
    exact hr
  exact closure_minimal hsub hClosed (causal_positiveCore_closure f hf)

#print axioms actual_filteredLineMap_causal
end MZResidue
