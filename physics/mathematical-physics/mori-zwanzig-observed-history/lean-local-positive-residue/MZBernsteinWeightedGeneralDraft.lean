import MZWeightedOperatorDraft

open Set Filter MeasureTheory
open scoped Topology BigOperators Interval ENNReal Matrix.Norms.Elementwise
namespace MZResidue.Bernstein
set_option maxHeartbeats 1200000
open Weighted
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

theorem forward_matrix_continuous_positive (C E : ℝ → Mat)
    (hc : ContinuousOn C (Ici 0)) (he : ContinuousOn E (Ici 0)) :
    ContinuousOn (forwardMatrix C E) (Ici 0) := by
  let C₀ := fun t => C (max 0 t)
  let E₀ := fun t => E (max 0 t)
  have hC₀ : Continuous C₀ :=
    hc.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hE₀ : Continuous E₀ :=
    he.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hp : Continuous (Function.uncurry (fun t s : ℝ => C₀ s*E₀ (t-s))) :=
    (hC₀.comp continuous_snd).mul (hE₀.comp (continuous_fst.sub continuous_snd))
  have hh : Continuous (forwardMatrix C₀ E₀) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hp continuous_id
  apply hh.continuousOn.congr
  intro t ht
  unfold forwardMatrix
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp [C₀,E₀,max_eq_right hs.1,max_eq_right (sub_nonneg.mpr hs.2)]

theorem weighted_continuous_variation_bounds (α : ℝ) (C E X : ℝ → Mat)
    (hc : ContinuousOn C (Ici 0)) (he : ContinuousOn E (Ici 0)) (hX : ContinuousOn X (Ici 0))
    (hA : ContinuousOn (forwardMatrix C E) (Ici 0))
    (hCi : IntegrableOn (fun t => ‖weight α C t‖) (Ioi 0))
    (hEi : IntegrableOn (fun t => ‖weight α E t‖) (Ioi 0))
    (hCfinite : weightedLInf α C≠⊤)
    (hvar : ∀ t≥0,X t=C t+forwardMatrix (forwardMatrix C E) X t)
    (hq : weightedL1 α C*weightedL1 α E<1) :
    let q := weightedL1 α C*weightedL1 α E
    let M := (weightedLInf α C).toReal
    (∀ t≥0,‖weight α X t‖≤M/(1-q) ∧
      ‖weight α (fun t => X t-C t) t‖≤q*M/(1-q)) ∧
    weightedLInf α X≤ENNReal.ofReal (M/(1-q)) ∧
    weightedLInf α (fun t => X t-C t)≤ENNReal.ofReal (q*M/(1-q)) := by
  let A := forwardMatrix C E
  have hMC (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun s => C s*E (t-s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact (hc.mono fun s hs => hs.1).mul
      (he.comp (continuous_const.sub continuous_id).continuousOn fun s hs => sub_nonneg.mpr hs.2)
  have hWC (t : ℝ) (ht : 0≤t) :
      IntervalIntegrable (fun s => weight α C s*weight α E (t-s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact ((weight_continuousOn α C _ hc).mono fun s hs => hs.1).mul
      ((weight_continuousOn α E _ he).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs => sub_nonneg.mpr hs.2)
  have hWN (t : ℝ) (ht : 0≤t) :
      IntervalIntegrable (fun s => ‖weight α C s‖*‖weight α E (t-s)‖) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact ((weight_continuousOn α C _ hc).norm.mono fun s hs => hs.1).mul
      ((weight_continuousOn α E _ he).norm.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs => sub_nonneg.mpr hs.2)
  have hB (t : ℝ) (ht : 0≤t) : weight α A t =
      ordered (weight α C) (weight α E) t :=
    weight_ordered α C _ t (hMC t ht)
  have htarg (t : ℝ) (ht : 0≤t) :
      IntervalIntegrable (fun s => A s*X (t-s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact (hA.mono (fun s hs => hs.1)).mul
      (hX.comp (continuous_const.sub continuous_id).continuousOn (fun s hs => sub_nonneg.mpr hs.2))
  have hAX (t : ℝ) (ht : 0≤t) : IntervalIntegrable
      (fun s => ordered (weight α C) (weight α E) s*weight α X (t-s)) volume 0 t := by
    have hpre : IntervalIntegrable (fun s => weight α A s*weight α X (t-s)) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht
      exact ((weight_continuousOn α A (Ici 0) hA).mono (fun s hs => hs.1)).mul
        ((weight_continuousOn α X (Ici 0) hX).comp (continuous_const.sub continuous_id).continuousOn
          (fun s hs => sub_nonneg.mpr hs.2))
    apply hpre.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le ht] at hs
    rw [hB s hs.1.le]
  have hv (t : ℝ) (ht : 0≤t) : weight α X t=weight α C t+
      ordered (ordered (weight α C) (weight α E)) (weight α X) t := by
    have hm : weight α X t=weight α (fun x => C x+forwardMatrix A X x) t := by
      unfold weight
      dsimp only
      rw [hvar t ht]
    rw [hm,weight_add,weight_ordered α A X t (htarg t ht)]
    congr 1
    change (∫ s in 0..t, weight α A s * weight α X (t-s)) =
      (∫ s in 0..t, ordered (weight α C) (weight α E) s * weight α X (t-s))
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hB s hs.1]
  have hp := pointwise_exact_contraction (weight α C) (weight α E) (weight α X)
    (weightedLInf α C).toReal ENNReal.toReal_nonneg (weight_continuousOn α X _ hX)
    (weightedLInf_norm_bound α C hc hCfinite) hCi hEi
    hWC hWN hAX hv hq
  refine ⟨fun t ht => ⟨(hp t ht).1,?_⟩,weightedLInf_le_of_pointwise α X _ (fun t ht => (hp t ht).1),
    weightedLInf_le_of_pointwise α _ _ (fun t ht => ?_)⟩
  · rw [weight_sub]
    exact (hp t ht).2
  · rw [weight_sub]
    exact (hp t ht).2

#print axioms weighted_continuous_variation_bounds
end MZResidue.Bernstein
