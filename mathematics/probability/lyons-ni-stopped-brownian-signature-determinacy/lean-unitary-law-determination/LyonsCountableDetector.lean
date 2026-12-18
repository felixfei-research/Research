import LyonsWordSeparation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace LyonsTransport
open Filter Set MeasureTheory
open scoped Topology BigOperators
variable {d : ℕ}

def detectorTime (n : ℕ) : ℂ := (((n+1:ℕ):ℝ)⁻¹:ℝ)

def detectors (q : List (Fin d)→ℝ) (p : List (Fin d) × ℕ) : ℂ :=
  matrixDev (letterPath p.1) 0 (Fin.last _) q (detectorTime p.2)

theorem detectorTime_tendsto : Tendsto detectorTime atTop (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have e : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ)⁻¹:ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h' : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
    exact h'.comp e
  · filter_upwards with n
    change detectorTime n ≠ 0
    unfold detectorTime
    exact_mod_cast (show (((n+1:ℕ):ℝ)⁻¹:ℝ) ≠ 0 by positivity)

theorem matrixDev_coeff_eq_of_time {k : ℕ} (B : Fin d → Mat k) (a b : Fin (k+1))
    (q t : List (Fin d)→ℝ) (hq : entireWords q) (ht : entireWords t)
    (h : ∀ n, matrixDev B a b q (detectorTime n) = matrixDev B a b t (detectorTime n)) :
    matrixCoeff B a b q = matrixCoeff B a b t := by
  have hEq : ∃ᶠ z in 𝓝[≠] (0:ℂ), matrixDev B a b q z = matrixDev B a b t z := by
    exact detectorTime_tendsto.frequently
      ((Eventually.of_forall h : ∀ᶠ n : ℕ in atTop,
        matrixDev B a b q (detectorTime n) = matrixDev B a b t (detectorTime n)).frequently)
  have full := (show AnalyticOnNhd ℂ (matrixDev B a b q) univ from fun z _ =>
    entire_matrixDev B a b q hq z).eqOn_of_preconnected_of_frequently_eq
    (fun z _ => entire_matrixDev B a b t ht z) isPreconnected_univ (mem_univ 0) hEq
  have F (s : List (Fin d)→ℝ) (hs : entireWords s) :
      HasFPowerSeriesAt (matrixDev B a b s) (FormalMultilinearSeries.ofScalars ℂ (matrixCoeff B a b s)) 0 := by
    let P := FormalMultilinearSeries.ofScalars ℂ (matrixCoeff B a b s)
    have htop : P.radius = ⊤ := FormalMultilinearSeries.radius_eq_top_of_summable_norm P
      (fun r => by simpa [P,FormalMultilinearSeries.ofScalars_norm] using
        matrix_coeff_summable B a b s hs r)
    have hp : P.sum = matrixDev B a b s := FormalMultilinearSeries.ofScalarsSum_eq_tsum _
    rw [← hp]
    exact (P.hasFPowerSeriesOnBall (by simp [htop])).hasFPowerSeriesAt
  have H := (F q hq).eq_formalMultilinearSeries_of_eventually (F t ht)
    (Eventually.of_forall fun z => full (mem_univ z))
  funext n
  have eq := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) H
  simpa [FormalMultilinearSeries.ofScalars] using eq

theorem detectors_inj (q t : List (Fin d)→ℝ) (hq : entireProjective q)
    (ht : entireProjective t) (h : detectors q = detectors t) : q=t := by
  funext w
  have E := matrixDev_coeff_eq_of_time (letterPath w) 0 (Fin.last _) q t
    ((entireProjective_iff q).mp hq) ((entireProjective_iff t).mp ht)
    (fun n => congrFun h (w,n))
  have e := congrFun E w.length
  rw [word_detector,word_detector] at e
  exact_mod_cast e

abbrev SignatureState (d : ℕ) := {q : List (Fin d)→ℝ // entireProjective q ∧ SignatureShuffle.GroupLike q}

theorem measurable_matrixDev {k : ℕ} (B : Fin d → Mat k) (a b : Fin (k+1)) (z : ℂ) :
    Measurable (fun q : SignatureState d => matrixDev B a b q.val z) := by
  apply measurable_of_tendsto_metrizable
    (f := fun N (q : SignatureState d) => ∑ n ∈ Finset.range N, matrixCoeff B a b q.val n * z^n)
  · intro N
    apply Finset.measurable_sum
    intro n _
    apply Measurable.mul_const
    unfold matrixCoeff
    apply Finset.measurable_sum
    intro w _
    have xc : Measurable (fun q : SignatureState d => q.val (List.ofFn w)) :=
      (measurable_pi_apply (List.ofFn w)).comp measurable_subtype_coe
    exact (Complex.continuous_ofReal.measurable.comp xc).const_mul _
  · apply tendsto_pi_nhds.2
    intro q
    apply Summable.tendsto_sum_tsum_nat
    apply Summable.of_norm
    simpa [norm_mul] using
      matrix_coeff_summable B a b q.val ((entireProjective_iff _).mp q.property.1) ‖z‖₊

theorem measurable_detectors :
    Measurable (fun q : SignatureState d => detectors q.val) := by
  apply measurable_pi_lambda
  intro p
  exact measurable_matrixDev _ _ _ _

#print axioms detectors_inj
#print axioms measurable_detectors
end LyonsTransport
