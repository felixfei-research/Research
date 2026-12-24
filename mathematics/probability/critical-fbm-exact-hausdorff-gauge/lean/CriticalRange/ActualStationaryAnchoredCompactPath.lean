import CriticalRange.ActualAffineFBMFiniteLaw
import CriticalRange.ActualPathLawOfDenseFiniteGrid

/-! The normalized anchored paths on a compact actual parameter set
live on a single probability law. This is a direct pushforward
consequence of literal finite stationarity and the continuous-path
measurable embedding, not a stationarity assumption on a path law. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

variable {Ω T V : Type} [MeasurableSpace Ω] [MetricSpace T]
variable [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V] [BorelSpace V]
variable [CompactSpace T] [SecondCountableTopology T] {d : ℕ}
variable [MeasurableSpace C(T,EuclideanSpace ℝ (Fin d))]
variable [BorelSpace C(T,EuclideanSpace ℝ (Fin d))]

/-- Literal recentering on the original sample space with time
parametrization `t`, and zero fallback only for exceptional paths. -/
def literalFBMAnchoredCompactPath
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (t : T → V) (b : V) (ω : Ω) :
    C(T,EuclideanSpace ℝ (Fin d)) :=
  ContinuousMap.mkD (fun u => x (ω,b+t u)-x (ω,b)) (ContinuousMap.const T 0)

private theorem anchored_compact_path_continuous_ae
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v))) (t : T → V) (ht : Continuous t) (b : V) :
    ∀ᵐ ω ∂P, Continuous (fun u => x (ω,b+t u)-x (ω,b)) := by
  filter_upwards [hcx] with ω h
  exact (h.comp (continuous_const.add ht)).sub continuous_const

theorem literal_fbm_anchored_compact_path_ae_eval
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v))) (t : T → V) (ht : Continuous t) (b : V) :
    ∀ᵐ ω ∂P, ∀ u : T, literalFBMAnchoredCompactPath x t b ω u = x (ω,b+t u)-x (ω,b) := by
  filter_upwards [anchored_compact_path_continuous_ae P x hcx t ht b] with ω h
  intro u
  exact ContinuousMap.mkD_apply_of_continuous (g := ContinuousMap.const T 0) (x := u) h

theorem literal_fbm_anchored_compact_path_aemeasurable
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v))) (t : T → V) (ht : Continuous t) (b : V) :
    AEMeasurable (literalFBMAnchoredCompactPath x t b) P := by
  have hEval (u : T) : Measurable (fun ω => x (ω,b+t u)-x (ω,b)) :=
    (hx.comp (measurable_id.prodMk measurable_const)).sub
      (hx.comp (measurable_id.prodMk measurable_const))
  exact aemeasurable_actual_continuous_path P _ (ContinuousMap.const T 0)
    (fun u => (hEval u).aemeasurable) (anchored_compact_path_continuous_ae P x hcx t ht b)

/-- Translation stationarity of the literal compact anchored path law,
including its a.e. continuous representative. -/
theorem literal_fbm_anchored_compact_path_law_stationary
    (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v)))
    (H : ℝ) (hH : 0<H) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (t : T → V) (ht : Continuous t) (b c : V) :
    P.map (literalFBMAnchoredCompactPath x t b) = P.map (literalFBMAnchoredCompactPath x t c) := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense T
  have hM (q : V) := literal_fbm_anchored_compact_path_aemeasurable P x hx hcx t ht q
  have hE (q : V) := literal_fbm_anchored_compact_path_ae_eval P x hcx t ht q
  apply actual_continuous_path_law_eq_of_finite_dense_restrictions D hDc hDd P P _ _ (hM b) (hM c)
  intro I
  let u : I → V := fun j => t ((j:D):T)
  have hsame (q : V) :
      P.map (fun (ω : Ω) (j : I) => x (ω,q+u j)-x (ω,q)) =
        P.map (fun (ω : Ω) (j : I) => x (ω,u j)) := by
    simpa only [literalAffineRecenteredFBM,Real.one_rpow,inv_one,one_smul] using
      literal_affine_fbm_finite_spatial_grid_law P x hx H 1 law hH zero_lt_one q u
  have hrepr (q : V) :
      P.map (fun ω => finiteDensePathEval D I (literalFBMAnchoredCompactPath x t q ω)) =
        P.map (fun (ω : Ω) (j : I) => x (ω,q+u j)-x (ω,q)) := by
    apply Measure.map_congr
    filter_upwards [hE q] with ω hω
    funext j
    exact hω ((j:D):T)
  rw [hrepr b,hrepr c,hsame b,hsame c]

end
end CriticalRange
