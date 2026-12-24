import CriticalRange.ActualSparseRationalCutoff
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! The pathwise support selection needed after the critical stochastic
tail estimate. The supporting set is a Borel increasing cutoff level
inside the actual compact path range. No supplied good set, uniform
pathwise radius, or atomlessness is required. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange
noncomputable section

variable {Ω T X : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace X]
variable [TopologicalSpace T]
variable [EMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

def actualCompactOccupationRange (J : Set T) (x : Ω × T → X) (ω : Ω) : Set X :=
  (fun t => x (ω,t)) '' J

def actualSparseGoodRangeLevel (J : Set T) (ν : Measure T) (x : Ω × T → X)
    (d : ℕ) (C : ℝ) (ω : Ω) (N : ℕ) : Set X :=
  actualCompactOccupationRange J x ω ∩
    {y | ∀ n ≥ N, actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)) (ω,y) ≤
      ENNReal.ofReal (4*criticalSparseMomentBudget C n*criticalTailMomentIndex n)}

theorem actual_sparse_good_range_level_measurable (J : Set T) (hJ : IsCompact J)
    (ν : Measure T) [SFinite ν]
    (x : Ω × T → X) (hx : Measurable x) (d : ℕ) (C : ℝ) (ω : Ω)
    (hω : Continuous (fun t => x (ω,t))) (N : ℕ) :
    MeasurableSet (actualSparseGoodRangeLevel J ν x d C ω N) := by
  have hK : MeasurableSet (actualCompactOccupationRange J x ω) :=
    (hJ.image hω).isClosed.measurableSet
  have hE : actualSparseGoodRangeLevel J ν x d C ω N =
      actualCompactOccupationRange J x ω ∩ ⋂ n : ℕ, ⋂ _ : N ≤ n,
        {y | actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)) (ω,y) ≤
          ENNReal.ofReal (4*criticalSparseMomentBudget C n*criticalTailMomentIndex n)} := by
    ext y
    simp only [actualSparseGoodRangeLevel,mem_inter_iff,mem_setOf_eq,mem_iInter]
  rw [hE]
  refine hK.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
  exact measurableSet_le
    ((actual_occupation_rational_cutoff_measurable ν x hx d _).comp measurable_prodMk_left)
    measurable_const

theorem actual_sparse_good_range_level_monotone (J : Set T) (ν : Measure T) (x : Ω × T → X)
    (d : ℕ) (C : ℝ) (ω : Ω) :
    Monotone (actualSparseGoodRangeLevel J ν x d C ω) := by
  intro N M hNM y hy
  exact ⟨hy.1, fun n hn => hy.2 n (hNM.trans hn)⟩

theorem actual_occupation_full_on_compact_range (J : Set T) (hJ : IsCompact J)
    (ν : Measure T) [IsProbabilityMeasure ν] (hνJ : ν J=1)
    (x : Ω × T → X) (hx : Measurable x) (ω : Ω)
    (hω : Continuous (fun t => x (ω,t))) :
    occupationOf ν x ω (actualCompactOccupationRange J x ω) = 1 := by
  have hf : Measurable (fun t => x (ω,t)) := hx.comp measurable_prodMk_left
  have hK : MeasurableSet (actualCompactOccupationRange J x ω) :=
    (hJ.image hω).isClosed.measurableSet
  rw [occupationOf,Measure.map_apply hf hK]
  have hp : J ⊆ (fun t => x (ω,t)) ⁻¹' actualCompactOccupationRange J x ω := by
    intro t ht
    exact ⟨t,ht,rfl⟩
  refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
  rw [← hνJ]
  exact measure_mono hp

/-- On a path with eventual bounds at occupation-a.e. points, an actual
measurable subset of the actual path range has mass at least one half
and a single cutoff valid at every point in that subset. -/
theorem actual_cutoff_selects_half_mass (J : Set T) (hJ : IsCompact J)
    (ν : Measure T) [IsProbabilityMeasure ν] (hνJ : ν J=1)
    (x : Ω × T → X) (hx : Measurable x) (d : ℕ) (C : ℝ) (ω : Ω)
    (hω : Continuous (fun t => x (ω,t)))
    (hcutoff : ∀ᵐ y ∂occupationOf ν x ω, ∀ᶠ n in atTop,
      actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)) (ω,y) ≤
        ENNReal.ofReal (4*criticalSparseMomentBudget C n*criticalTailMomentIndex n)) :
    ∃ N, MeasurableSet (actualSparseGoodRangeLevel J ν x d C ω N) ∧
      (1/2 : ℝ≥0∞) ≤ occupationOf ν x ω (actualSparseGoodRangeLevel J ν x d C ω N) := by
  let μ := occupationOf ν x ω
  have hf : Measurable (fun t => x (ω,t)) := hx.comp measurable_prodMk_left
  have hμ : μ univ = 1 := by
    change occupationOf ν x ω univ = 1
    rw [occupationOf,Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  let K := actualCompactOccupationRange J x ω
  have hK : MeasurableSet K := (hJ.image hω).isClosed.measurableSet
  have hKa : ∀ᵐ y ∂μ, y∈K :=
    (ae_mem_iff_measure_eq hK.nullMeasurableSet).2
      ((actual_occupation_full_on_compact_range J hJ ν hνJ x hx ω hω).trans hμ.symm)
  let E := actualSparseGoodRangeLevel J ν x d C ω
  have hE (N) : MeasurableSet (E N) :=
    actual_sparse_good_range_level_measurable J hJ ν x hx d C ω hω N
  have hUa : ∀ᵐ y ∂μ, y ∈ ⋃ N, E N := by
    filter_upwards [hKa,hcutoff] with y hY hB
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hB
    exact mem_iUnion.2 ⟨N,hY,hN⟩
  have hU : μ (⋃ N, E N) = 1 :=
    ((ae_mem_iff_measure_eq (MeasurableSet.iUnion hE).nullMeasurableSet).1 hUa).trans hμ
  have hmono : Monotone E := actual_sparse_good_range_level_monotone J ν x d C ω
  rw [hmono.measure_iUnion] at hU
  have hhalf : (1/2:ℝ≥0∞) < ⨆ N, μ (E N) := by rw [hU]; norm_num
  obtain ⟨N,hN⟩ := lt_iSup_iff.1 hhalf
  exact ⟨N,hE N,hN.le⟩

/-- Conditional stochastic-to-geometric join: the actual occupation
cutoff factorial input implies a deterministic positive lower bound on
the diameter Hausdorff measure of the actual compact path range almost
surely. The exact cutoff moment bound is still a named hypothesis here. -/
theorem actual_compact_range_positive_of_cutoff_moments
    (J : Set T) (hJ : IsCompact J) (P : Measure Ω) (ν : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hνJ : ν J=1) (x : Ω × T → X) (hx : Measurable x)
    (hcts : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (d : ℕ) (hd : 0<d) (C : ℝ) (hC : 0<C)
    (hMoment : ∀ n m : ℕ, 0<m →
        (∫⁻ p, (actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)) p)^m
          ∂occupationJointLaw P ν x) ≤
            (m.factorial:ℝ≥0∞)*(ENNReal.ofReal (criticalSparseMomentBudget C n))^m) :
    ∃ b : ℝ, 0<b ∧ ∀ᵐ ω ∂P,
      ENNReal.ofReal b ≤ criticalDiameterMeasure d (actualCompactOccupationRange J x ω) := by
  let C' : ℝ≥0∞ := ENNReal.ofReal (criticalSparseDensityConstant d C)
  have hC'₀ : C' ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (critical_sparse_density_constant_pos d hC)).ne'
  have hCprimeTop : C' ≠ ∞ := ENNReal.ofReal_ne_top
  have h₂₀ : (2:ℝ≥0∞)^d ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₂Top : (2:ℝ≥0∞)^d ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hD₀ : C'*(2:ℝ≥0∞)^d ≠ 0 := mul_ne_zero hC'₀ h₂₀
  have hDTop : C'*(2:ℝ≥0∞)^d ≠ ∞ := ENNReal.mul_ne_top hCprimeTop h₂Top
  let b' : ℝ≥0∞ := (C'*(2:ℝ≥0∞)^d)⁻¹*(1/2:ℝ≥0∞)
  have hb₀ : b' ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hDTop) (by norm_num)
  have hbTop : b' ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hD₀) (by norm_num)
  refine ⟨b'.toReal,ENNReal.toReal_pos hb₀ hbTop,?_⟩
  have htail := actual_occupation_factorial_moments_imply_eventual_cutoff P ν x hx
    (criticalSparseMomentBudget C) (fun n => by unfold criticalSparseMomentBudget; positivity)
    (fun n => actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)))
    (fun n => actual_occupation_rational_cutoff_measurable ν x hx d _) hMoment
  filter_upwards [hcts,htail] with ω hω hcut
  obtain ⟨N,hE,hHalf⟩ := actual_cutoff_selects_half_mass J hJ ν hνJ x hx d C ω hω hcut
  let E := actualSparseGoodRangeLevel J ν x d C ω N
  let K := actualCompactOccupationRange J x ω
  let R := ENNReal.ofReal (criticalSparseRadius N)
  have hR : 0<R := ENNReal.ofReal_pos.mpr (critical_sparse_radius_pos N)
  have hlocal : ∀ y∈E, ∀ s, 0<s → s<R →
      occupationOf ν x ω (EMetric.ball y s) ≤ C'*criticalDiameterGauge d s := by
    intro y hy s hs hsu
    have hsTop : s ≠ ∞ := ne_of_lt (hsu.trans_le le_top)
    have hs' : 0<s.toReal := ENNReal.toReal_pos hs.ne' hsTop
    have hsu' : s.toReal < criticalSparseRadius N := by
      change s < ENNReal.ofReal (criticalSparseRadius N) at hsu
      rw [← ENNReal.ofReal_toReal hsTop] at hsu
      exact lt_of_not_ge fun hh => (not_le_of_gt hsu) (ENNReal.ofReal_le_ofReal hh)
    obtain ⟨n,hn,hl,hu⟩ := critical_sparse_window_exists N hs' hsu'.le
    have hB := actual_occupation_bound_in_sparse_window ν x d C s.toReal (ω,y)
      n hC hs' hl hu (hy.2 n hn)
    simpa only [C',ENNReal.ofReal_toReal hsTop] using hB
  rw [ENNReal.ofReal_toReal hbTop]
  exact (literal_critical_half_mass_lower (occupationOf ν x ω) hd E K hE
    (fun _ hy => hy.1) hHalf hC'₀ hCprimeTop hR hlocal).2

end
end CriticalRange
