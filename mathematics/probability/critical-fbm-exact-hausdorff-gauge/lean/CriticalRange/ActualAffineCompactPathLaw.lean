import CriticalRange.ActualAffineFBMFiniteLaw
import CriticalRange.ActualPathLawOfDenseFiniteGrid

/-! Exact positive affine normalization law on the original compact
continuous path space. This is a joint law of the full path, not merely
equality of one-box Hausdorff mass marginals. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

variable {Ω T V : Type} [MeasurableSpace Ω] [MetricSpace T]
variable [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V] [BorelSpace V]
variable [CompactSpace T] [SecondCountableTopology T] {d : ℕ}
variable [MeasurableSpace C(T,EuclideanSpace ℝ (Fin d))]
variable [BorelSpace C(T,EuclideanSpace ℝ (Fin d))]

/-- The actual sampled compact path (zero only as a fallback when it
fails to be continuous). -/
def literalFBMCompactPath (x : Ω × V → EuclideanSpace ℝ (Fin d)) (t : T → V) (ω : Ω) :
    C(T,EuclideanSpace ℝ (Fin d)) :=
  ContinuousMap.mkD (fun u => x (ω,t u)) (ContinuousMap.const T 0)

theorem literal_fbm_compact_path_ae_eval (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v))) (t : T → V) (ht : Continuous t) :
    ∀ᵐ ω ∂P, ∀ u : T, literalFBMCompactPath x t ω u = x (ω,t u) := by
  filter_upwards [hcx] with ω hω
  intro u
  exact ContinuousMap.mkD_apply_of_continuous (g := ContinuousMap.const T 0) (x:=u) (hω.comp ht)

theorem literal_fbm_compact_path_aemeasurable (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v)))
    (t : T → V) (ht : Continuous t) : AEMeasurable (literalFBMCompactPath x t) P := by
  exact aemeasurable_actual_continuous_path P _ (ContinuousMap.const T 0)
    (fun u => (hx.comp (measurable_id.prodMk measurable_const)).aemeasurable)
    (hcx.mono fun _ hω => hω.comp ht)

/-- Actual affine recentering preserves the complete compact path law,
including all finite families of compact restrictions after measurable
transport. -/
theorem literal_fbm_actual_affine_compact_path_law
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun v => x (ω,v)))
    (H a : ℝ) (hH : 0<H) (ha : 0<a) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b : V) (t : T → V) (ht : Continuous t) :
    P.map (literalFBMCompactPath (literalAffineRecenteredFBM x H a b) t) =
      P.map (literalFBMCompactPath x t) := by
  let y := literalAffineRecenteredFBM x H a b
  have hy : Measurable y := literal_affine_recentered_fbm_measurable x hx H a b
  have hcy : ∀ᵐ ω ∂P, Continuous (fun v => y (ω,v)) := by
    filter_upwards [hcx] with ω hω
    have hshift : Continuous (fun v : V => b+a • v) := continuous_const.add (continuous_id.const_smul a)
    change Continuous (fun v : V => ((a^H)⁻¹ : ℝ) • (x (ω,b+a • v)-x (ω,b)))
    have hPath : Continuous (fun v : V => x (ω,b+a • v)) := hω.comp hshift
    have hConst : Continuous (fun _ : V => x (ω,b)) := continuous_const
    exact (hPath.sub hConst).const_smul ((a^H)⁻¹ : ℝ)
  have hxm := literal_fbm_compact_path_aemeasurable P x hx hcx t ht
  have hym := literal_fbm_compact_path_aemeasurable P y hy hcy t ht
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense T
  apply actual_continuous_path_law_eq_of_finite_dense_restrictions D hDc hDd P P _ _ hym hxm
  intro I
  let u : I → V := fun j => t ((j:D):T)
  calc
    _ = P.map (fun (ω : Ω) (j : I) => y (ω,u j)) := by
      apply Measure.map_congr
      filter_upwards [literal_fbm_compact_path_ae_eval P y hcy t ht] with ω hω
      funext j
      exact hω ((j:D):T)
    _ = P.map (fun (ω : Ω) (j : I) => x (ω,u j)) :=
      literal_affine_fbm_finite_spatial_grid_law P x hx H a law hH ha b u
    _ = _ := by
      symm
      apply Measure.map_congr
      filter_upwards [literal_fbm_compact_path_ae_eval P x hcx t ht] with ω hω
      funext j
      exact hω ((j:D):T)

end
end CriticalRange
