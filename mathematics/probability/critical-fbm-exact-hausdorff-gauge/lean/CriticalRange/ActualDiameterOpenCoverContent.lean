import CriticalRange.LiteralDiameterMass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Thickening

/-! Exact Borel-measurability bridge for generalized diameter measure.
The unrestricted cutoff in `Measure.mkMetric_apply` is compared with
the actual infimum over countable open covers, using small metric
thickenings, not a supplied equality of cover costs. On a compact
domain the strict sublevels of the open cutoff cost are open in the
compact-open path space. This is source only and has not been built. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology NNReal

namespace CriticalRange
noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The same zero-on-empty convention as the stock metric measure. -/
def actualDiameterCoverCharge (g : ℝ≥0∞ → ℝ≥0∞) (U : Set X) : ℝ≥0∞ :=
  ⨆ _ : U.Nonempty, g (EMetric.diam U)

def actualDiameterSequenceCost (g : ℝ≥0∞ → ℝ≥0∞) (U : ℕ → Set X) : ℝ≥0∞ :=
  ∑' n, actualDiameterCoverCharge g (U n)

def actualUnrestrictedDiameterCutoff (g : ℝ≥0∞ → ℝ≥0∞)
    (K : Set X) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, EMetric.diam (U n) ≤ δ),
    actualDiameterSequenceCost g U

def actualOpenDiameterCutoff (g : ℝ≥0∞ → ℝ≥0∞)
    (K : Set X) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : ∀ n, IsOpen (U n)) (_ : K ⊆ ⋃ n, U n)
    (_ : ∀ n, EMetric.diam (U n) ≤ δ), actualDiameterSequenceCost g U

theorem actual_unrestricted_diameter_cutoff_antitone (g : ℝ≥0∞ → ℝ≥0∞)
    (K : Set X) : Antitone (actualUnrestrictedDiameterCutoff g K) := by
  intro a b hab
  unfold actualUnrestrictedDiameterCutoff
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hD => ?_
  exact iInf₂_le_of_le U hU (iInf_le _ (fun n => (hD n).trans hab))

theorem actual_unrestricted_cutoff_le_open_cutoff (g : ℝ≥0∞ → ℝ≥0∞)
    (K : Set X) (δ : ℝ≥0∞) :
    actualUnrestrictedDiameterCutoff g K δ ≤ actualOpenDiameterCutoff g K δ := by
  unfold actualUnrestrictedDiameterCutoff actualOpenDiameterCutoff
  refine le_iInf fun U => le_iInf fun _ => le_iInf fun hU => le_iInf fun hD => ?_
  exact iInf₂_le_of_le U hU (iInf_le _ hD)

/-- Any set at strictly smaller diameter admits an open enlargement
with arbitrarily small extra charge, by right-nearby thickening. -/
theorem actual_diameter_open_enlargement (g : ℝ≥0∞ → ℝ≥0∞)
    (V : Set X) {δ ε : ℝ≥0∞} (hV : EMetric.diam V < δ)
    (hε : 0<ε) (hg : ContinuousAt g (EMetric.diam V)) (hfin : g (EMetric.diam V) ≠ ∞) :
    ∃ U : Set X, V ⊆ U ∧ IsOpen U ∧ EMetric.diam U ≤ δ ∧
      actualDiameterCoverCharge g U ≤ actualDiameterCoverCharge g V + ε := by
  classical
  by_cases hne : V.Nonempty
  · let D : ℝ≥0 → ℝ≥0∞ := fun r => EMetric.diam (Metric.thickening (r:ℝ) V)
    haveI : NeBot (𝓝[>] (0:ℝ≥0)) := nhdsGT_neBot_of_exists_gt ⟨1,by norm_num⟩
    have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ≥0), 0 < r := self_mem_nhdsWithin
    have hcoe₀ : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) (𝓝 (0:ℝ≥0)) (𝓝 0) := by
      simpa only [ENNReal.coe_zero] using
        (ENNReal.continuous_coe.continuousAt (x := (0:ℝ≥0))).tendsto
    have hcoe : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) (𝓝[>] (0:ℝ≥0)) (𝓝 0) :=
      hcoe₀.mono_left nhdsWithin_le_nhds
    have hdbl : Tendsto (fun r : ℝ≥0 => (2:ℝ≥0∞)*(r:ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)) hcoe (Or.inr (by norm_num))
    have hhi : Tendsto (fun r : ℝ≥0 => EMetric.diam V + 2*(r:ℝ≥0∞))
        (𝓝[>] 0) (𝓝 (EMetric.diam V)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdbl
    have hlo : ∀ᶠ r in 𝓝[>] (0:ℝ≥0), EMetric.diam V ≤ D r := hpos.mono fun r hr =>
      EMetric.diam_mono (Metric.self_subset_thickening (by exact_mod_cast hr) V)
    have hDom : Tendsto D (𝓝[>] 0) (𝓝 (EMetric.diam V)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi hlo
        (Filter.Eventually.of_forall fun r => Metric.ediam_thickening_le r)
    have hGC := hg.tendsto.comp hDom
    have hw : actualDiameterCoverCharge g V = g (EMetric.diam V) := by
      simp [actualDiameterCoverCharge,hne]
    have hEvents : ∀ᶠ r in 𝓝[>] (0:ℝ≥0),
        0 < r ∧ D r < δ ∧ g (D r) < g (EMetric.diam V)+ε :=
      hpos.and ((hDom.eventually (Iio_mem_nhds hV)).and
        (hGC.eventually (Iio_mem_nhds (ENNReal.lt_add_right hfin hε.ne'))))
    obtain ⟨r,hr,hD,hcost⟩ := hEvents.exists
    refine ⟨Metric.thickening (r:ℝ) V, Metric.self_subset_thickening (by exact_mod_cast hr) V,
      Metric.isOpen_thickening,hD.le,?_⟩
    rw [hw]
    exact (iSup_le fun _ => le_rfl).trans hcost.le
  · have h0 : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅,h0.le,isOpen_empty,by simp,?_⟩
    simp [h0,actualDiameterCoverCharge]

/-- Compare the open cutoff to a strictly smaller unrestricted cutoff.
The extra charges sum to at most an arbitrary positive real tolerance;
the comparison does not assume extremal covers exist. -/
theorem actual_open_cutoff_le_unrestricted_of_approx (g : ℝ≥0∞ → ℝ≥0∞)
    (K : Set X) {r δ : ℝ≥0∞}
    (happrox : ∀ V : Set X, EMetric.diam V ≤ r → ∀ ε : ℝ≥0∞, 0<ε →
      ∃ U : Set X, V ⊆ U ∧ IsOpen U ∧ EMetric.diam U ≤ δ ∧
        actualDiameterCoverCharge g U ≤ actualDiameterCoverCharge g V + ε) :
    actualOpenDiameterCutoff g K δ ≤ actualUnrestrictedDiameterCutoff g K r := by
  unfold actualUnrestrictedDiameterCutoff
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hd => ?_
  apply ENNReal.le_of_forall_pos_le_add
  intro e he _
  let q : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹
  let budget : ℕ → ℝ≥0∞ := fun n => (e:ℝ≥0∞)*q^(n+1)
  have hq : q ≠ 0 := (ENNReal.inv_pos.mpr (by norm_num : (2:ℝ≥0∞) ≠ ∞)).ne'
  have hbpos (n : ℕ) : 0<budget n :=
    ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr he.ne') (pow_ne_zero _ hq)
  have hsum : (∑' n, budget n) = (e:ℝ≥0∞) := by
    dsimp only [budget,q]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
      inv_inv, ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
        (by norm_num : (2:ℝ≥0∞)≠∞), mul_one]
  choose U hsub hO hD hc using fun n => happrox (V n) (hd n) (budget n) (hbpos n)
  have hU : K ⊆ ⋃ n, U n := hV.trans (iUnion_mono hsub)
  calc
    _ ≤ actualDiameterSequenceCost g U := by
      unfold actualOpenDiameterCutoff
      exact iInf_le_of_le U (iInf_le_of_le hO (iInf_le_of_le hU (iInf_le _ hD)))
    _ ≤ ∑' n, (actualDiameterCoverCharge g (V n)+budget n) := ENNReal.tsum_le_tsum hc
    _ = actualDiameterSequenceCost g V + (e:ℝ≥0∞) := by
      simp only [ENNReal.tsum_add,hsum,actualDiameterSequenceCost]

/-- Every strict sublevel of the actual open-cover cost is open on the
compact-open path space. The union is allowed to be uncountable;
measurability comes from openness rather than a countability claim. -/
theorem measurable_actual_open_cost_on_continuous_paths {T : Type*}
    [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace C(T, X)] [BorelSpace C(T, X)]
    (g : ℝ≥0∞ → ℝ≥0∞) (δ : ℝ≥0∞) :
    Measurable (fun f : C(T, X) => actualOpenDiameterCutoff g (range f) δ) := by
  refine measurable_of_Iio fun a => ?_
  have heq :
      (fun f : C(T, X) => actualOpenDiameterCutoff g (range f) δ) ⁻¹' Iio a =
        ⋃ (U : ℕ → Set X) (_ : ∀ n, IsOpen (U n)) (_ : ∀ n, EMetric.diam (U n) ≤ δ)
          (_ : actualDiameterSequenceCost g U < a),
            {f : C(T, X) | MapsTo f univ (⋃ n, U n)} := by
    ext f
    simp only [mem_preimage,mem_Iio,actualOpenDiameterCutoff,iInf_lt_iff,mem_iUnion,mem_setOf_eq]
    constructor
    · rintro ⟨U,hOpen,hCover,hD,hCost⟩
      exact ⟨U,hOpen,hD,hCost,fun t _ => hCover ⟨t,rfl⟩⟩
    · rintro ⟨U,hOpen,hD,hCost,hMap⟩
      refine ⟨U,hOpen,?_,hD,hCost⟩
      rintro y ⟨t,rfl⟩
      exact hMap (mem_univ t)
  rw [heq]
  exact (isOpen_iUnion fun U => isOpen_iUnion fun hOpen => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => ContinuousMap.isOpen_setOf_mapsTo isCompact_univ
      (isOpen_iUnion hOpen)).measurableSet

/-- Local continuity and a cofinal countable small-radius ladder suffice
to identify the open-content supremum with the actual metric measure. -/
theorem actual_metric_measure_eq_iSup_open_cutoffs [MeasurableSpace X] [BorelSpace X]
    (g : ℝ≥0∞ → ℝ≥0∞) (K : Set X) (rad : ℕ → ℝ≥0∞) (R : ℝ≥0∞)
    (hPos : ∀ n, 0<rad n) (hSmall : ∀ n, rad n<R)
    (hCof : ∀ δ : ℝ≥0∞, 0<δ → ∃ n, rad n≤δ)
    (hCont : ∀ r, r<R → ContinuousAt g r)
    (hFin : ∀ r, r<R → g r ≠ ∞) :
    Measure.mkMetric g K = ⨆ n, actualOpenDiameterCutoff g K (rad n) := by
  have hmeasure : Measure.mkMetric g K = ⨆ δ : ℝ≥0∞, ⨆ _ : 0<δ,
      actualUnrestrictedDiameterCutoff g K δ := by
    simpa only [actualUnrestrictedDiameterCutoff,actualDiameterSequenceCost,
      actualDiameterCoverCharge] using (Measure.mkMetric_apply g K)
  rw [hmeasure]
  apply le_antisymm
  · refine iSup₂_le fun δ hδ => ?_
    obtain ⟨n,hn⟩ := hCof δ hδ
    calc
      _ ≤ actualUnrestrictedDiameterCutoff g K (rad n) :=
        actual_unrestricted_diameter_cutoff_antitone g K hn
      _ ≤ actualOpenDiameterCutoff g K (rad n) :=
        actual_unrestricted_cutoff_le_open_cutoff g K (rad n)
      _ ≤ _ := le_iSup (fun n => actualOpenDiameterCutoff g K (rad n)) n
  · refine iSup_le fun n => ?_
    have hradTop : rad n ≠ ∞ := ne_top_of_lt ((hSmall n).trans_le le_top)
    have hhalf : rad n / 2 < rad n := ENNReal.half_lt_self (hPos n).ne' hradTop
    have hhalfPos : 0 < rad n / 2 := ENNReal.div_pos (hPos n).ne' (by norm_num)
    have hO : actualOpenDiameterCutoff g K (rad n) ≤
        actualUnrestrictedDiameterCutoff g K (rad n/2) := by
      apply actual_open_cutoff_le_unrestricted_of_approx
      intro V hV ε hε
      have hV' := hV.trans_lt hhalf
      have hVR := hV'.trans (hSmall n)
      exact actual_diameter_open_enlargement g V hV' hε (hCont _ hVR) (hFin _ hVR)
    exact hO.trans (le_iSup₂_of_le (rad n/2) hhalfPos le_rfl)

end
end CriticalRange
