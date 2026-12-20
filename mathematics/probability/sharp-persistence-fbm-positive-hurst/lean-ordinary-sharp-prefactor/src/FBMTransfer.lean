import FBMState
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
The original [0,1] event is pushed forward as a finite history submeasure, not
replaced by a stationary sample. The product past/innovation assumption is the
interface to the Brownian construction. Translation touches only U_H.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PositiveHurstFBM

def normal : Measure ℝ := gaussianReal 0 1
instance : IsProbabilityMeasure normal := by unfold normal; infer_instance

def stationary (ω : Measure Rest) : Measure State := normal.prod ω
instance (ω : Measure Rest) [IsProbabilityMeasure ω] : IsProbabilityMeasure (stationary ω) := by
  unfold stationary
  infer_instance

def factor (d x : ℝ) : ℝ := Real.exp (-d * x - d ^ 2 / 2)
def factorENN (d x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (factor d x)

@[fun_prop] theorem measurable_factor (d : ℝ) : Measurable (factor d) := by
  unfold factor
  fun_prop

@[fun_prop] theorem measurable_factorENN (d : ℝ) : Measurable (factorENN d) :=
  (measurable_factor d).ennreal_ofReal

theorem gaussianPDF_translate (d x : ℝ) :
    gaussianPDF (-d) 1 x = gaussianPDF 0 1 x * factorENN d x := by
  have hre : gaussianPDFReal (-d) 1 x = gaussianPDFReal 0 1 x * factor d x := by
    unfold gaussianPDFReal factor
    simp only [NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [gaussianPDF, factorENN, hre, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem map_normal_shift (d : ℝ) :
    normal.map (fun x ↦ x - d) = normal.withDensity (factorENN d) := by
  unfold normal
  rw [gaussianReal_map_sub_const, zero_sub]
  rw [gaussianReal_of_var_ne_zero (-d) one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (measurable_factorENN d)]
  congr 1
  exact funext (gaussianPDF_translate d)

theorem stationary_shift (d : ℝ) (ω : Measure Rest) [IsProbabilityMeasure ω] :
    (stationary ω).map (shift d) =
      (stationary ω).withDensity (fun z ↦ factorENN d z.1) := by
  change (normal.prod ω).map (Prod.map (· - d) id) =
    (normal.prod ω).withDensity _
  rw [← Measure.map_prod_map _ _ (measurable_id'.sub_const _) measurable_id,
    Measure.map_id, map_normal_shift, prod_withDensity_left (measurable_factorENN d)]

def shiftedWeight (d : ℝ) (g : State → ℝ≥0∞) (z : State) : ℝ≥0∞ :=
  g (unshift d z) * factorENN d z.1

@[fun_prop] theorem measurable_shiftedWeight (d : ℝ) {g : State → ℝ≥0∞} (hg : Measurable g) :
    Measurable (shiftedWeight d g) :=
  (hg.comp (measurable_unshift d)).mul ((measurable_factorENN d).comp measurable_fst)

/-- Actual one-coordinate Gaussian translation with the early weight still in place. -/
theorem shifted_weighted_measure (d : ℝ) (ω : Measure Rest) [IsProbabilityMeasure ω]
    {g : State → ℝ≥0∞} (hg : Measurable g) :
    ((stationary ω).withDensity g).map (shift d) =
      (stationary ω).withDensity (shiftedWeight d g) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let j : State → ℝ≥0∞ := fun z ↦ g (unshift d z) * f z
  have hj : Measurable j := (hg.comp (measurable_unshift d)).mul hf
  have hd := measurable_shift d
  have hcomp : Measurable (fun z ↦ f (shift d z)) := hf.comp hd
  rw [lintegral_map hf hd,
    lintegral_withDensity_eq_lintegral_mul _ hg hcomp]
  have hfun : g * (fun z ↦ f (shift d z)) = fun z ↦ j (shift d z) := by
    funext z
    change g z * f (shift d z) = g (unshift d (shift d z)) * f (shift d z)
    rw [unshift_shift]
  rw [hfun]
  have hfac : Measurable (fun z : State ↦ factorENN d z.1) :=
    (measurable_factorENN d).comp measurable_fst
  rw [← lintegral_map hj hd, stationary_shift d ω,
    lintegral_withDensity_eq_lintegral_mul _ hfac hj,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_shiftedWeight d hg) hf]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, shiftedWeight, j]
  ac_rfl

def earlyWeight (m μ : Measure State) (z : State) : ℝ≥0∞ := min (m.rnDeriv μ z) 1

@[fun_prop] theorem measurable_earlyWeight (m μ : Measure State) :
    Measurable (earlyWeight m μ) :=
  (Measure.measurable_rnDeriv _ _).min measurable_const

theorem earlyWeight_le_one (m μ : Measure State) (z : State) : earlyWeight m μ z ≤ 1 :=
  min_le_right _ _

theorem withDensity_earlyWeight {m μ : Measure State} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (h : m ≤ μ) : μ.withDensity (earlyWeight m μ) = m := by
  have ha : earlyWeight m μ =ᵐ[μ] m.rnDeriv μ := by
    filter_upwards [Measure.rnDeriv_le_one_of_le h] with z hz
    exact min_eq_left hz
  rw [withDensity_congr_ae ha, Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h)]

theorem shiftedWeight_ne_top (d : ℝ) {g : State → ℝ≥0∞} (hg : ∀ z, g z ≤ 1) (z : State) :
    shiftedWeight d g z ≠ ∞ :=
  ENNReal.mul_ne_top ((hg _).trans_lt ENNReal.one_lt_top).ne (by simp [factorENN])

theorem shiftedWeight_memLp (d : ℝ) (ω : Measure Rest) [IsProbabilityMeasure ω]
    {g : State → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ z, g z ≤ 1) :
    MemLp (fun z ↦ (shiftedWeight d g z).toReal) 2 (stationary ω) := by
  let j : State → ℝ := fun z ↦ (shiftedWeight d g z).toReal
  have hj : Measurable j := (measurable_shiftedWeight d hg).ennreal_toReal
  have hbase : Integrable (fun x : ℝ ↦ (factor d x) ^ 2) normal := by
    convert (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-2 * d)).mul_const
      (Real.exp (-(d ^ 2))) using 1
    ext x
    unfold factor
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hm : Measurable (fun x : ℝ ↦ (factor d x) ^ 2) := (measurable_factor d).pow_const _
  have hfst : (stationary ω).map Prod.fst = normal := by
    simp [stationary, Measure.map_fst_prod]
  have hmajor : Integrable (fun z : State ↦ (factor d z.1) ^ 2) (stationary ω) := by
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [hfst]
  refine (memLp_two_iff_integrable_sq hj.aestronglyMeasurable).mpr
    (hmajor.mono' (hj.pow_const _).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_))
  have hnonneg : 0 ≤ j z := ENNReal.toReal_nonneg
  have hle : j z ≤ factor d z.1 := by
    change ((g (unshift d z)) * factorENN d z.1).toReal ≤ factor d z.1
    have hfac : 0 ≤ factor d z.1 := Real.exp_nonneg _
    rw [ENNReal.toReal_mul, factorENN, ENNReal.toReal_ofReal hfac]
    exact mul_le_of_le_one_left hfac (by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hg1 (unshift d z)))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hnonneg hle _

section Transfer

variable {P N : Type*} [MeasurableSpace P] [MeasurableSpace N]

def historySet (past : P → ℝ → ℝ) : Set P := {p | wallCheck 0 1 1 (past p)}
def historyLaw (μ : Measure P) (past : P → ℝ → ℝ) (y : P → State) : Measure State :=
  (μ.restrict (historySet past)).map y

def killedSet (H s : ℝ) (I : N → Bool → ℝ → ℝ) : Set (State × N) :=
  {q | lateCheck H s q.1 (I q.2)}

/-- The killed operator applied to the indicator of the strict half-space at
the terminal time. observe_endpoint identifies the tested terminal variable
with observation of the actual re-whitened compressed endpoint. -/
def killedTerminal (H s : ℝ) (ν : Measure N) (I : N → Bool → ℝ → ℝ) (y : State) : ℝ≥0∞ :=
  ∫⁻ n, (killedSet H s I).indicator (1 : State × N → ℝ≥0∞) (y, n) ∂ν

theorem measurable_observed_future (H u : ℝ) (I : N → Bool → ℝ → ℝ)
    (hI : ∀ i u, Measurable (fun n ↦ I n i u)) :
    Measurable (fun q : State × N ↦ future H q.1 (I q.2) u) := by
  have hs (i : Bool) : Measurable (fun q : State × N ↦ slowFuture H q.1 (I q.2) i u) := by
    unfold slowFuture
    exact ((((measurable_slowValue H i).comp measurable_fst).const_mul _).add
      ((measurable_countablePair _).comp ((measurable_fastNormal _).comp measurable_fst))).add
        ((hI i u).comp measurable_snd)
  exact (hs true).add (hs false)

theorem measurableSet_killedSet (H s : ℝ) (I : N → Bool → ℝ → ℝ)
    (hI : ∀ i u, Measurable (fun n ↦ I n i u)) : MeasurableSet (killedSet H s I) :=
  (measurable_wallCheck 1 (Real.exp s) 0
    (fun q : State × N ↦ fun r ↦ future H q.1 (I q.2) (Real.log r))
    (fun _ ↦ measurable_observed_future H _ I hI)).inter
    (measurableSet_lt (measurable_observed_future H s I hI) measurable_const)

theorem measurable_killedTerminal (H s : ℝ) (ν : Measure N) [IsProbabilityMeasure ν]
    (I : N → Bool → ℝ → ℝ) (hI : ∀ i u, Measurable (fun n ↦ I n i u)) :
    Measurable (killedTerminal H s ν I) :=
  (measurable_one.indicator (measurableSet_killedSet H s I hI)).lintegral_prod_right'

def originalEvent (H T : ℝ) (past : P → ℝ → ℝ) (y : P → State)
    (I : N → Bool → ℝ → ℝ) : Set (P × N) :=
  {q | ∀ r ∈ Icc 0 T, original H (past q.1) (y q.1) (I q.2) r ≤ 1}

theorem historyLaw_le (μ : Measure P) (past : P → ℝ → ℝ)
    {y : P → State} (hy : Measurable y) :
    historyLaw μ past y ≤ μ.map y :=
  Measure.map_mono Measure.restrict_le_self hy

/-- Exact original-time survival transfer. The genuine Brownian realization
must discharge hStat/hCt and the terminal non-atom. There is no assumption
of pre-existing transfer, replacement of the early history, discretized wall,
or dominant eigenvalue. -/
theorem original_persistence_eq_shifted_kill (H : ℝ) (hσ : sigma H true ≠ 0)
    {T : ℝ} (hT : 1 ≤ T) (μ : Measure P) [IsProbabilityMeasure μ]
    (ν : Measure N) [IsProbabilityMeasure ν] (ω : Measure Rest) [IsProbabilityMeasure ω]
    (past : P → ℝ → ℝ) (hPast : ∀ r, Measurable (fun p ↦ past p r))
    (y : P → State) (hy : Measurable y) (hStat : μ.map y = stationary ω)
    (I : N → Bool → ℝ → ℝ) (hI : ∀ i u, Measurable (fun n ↦ I n i u))
    (hJoin : ∀ p, past p 1 = observe H (y p)) (hOrigin : ∀ n i, I n i 0 = 0)
    (hCt : ∀ᵐ q ∂μ.prod ν, ContinuousOn (original H (past q.1) (y q.1) (I q.2)) (Icc 0 T))
    (hEnd : ∀ᵐ q ∂μ.prod ν, original H (past q.1) (y q.1) (I q.2) T ≠ 1) :
    (μ.prod ν) (originalEvent H T past y I) =
      ∫⁻ z, shiftedWeight (delta H) (earlyWeight (historyLaw μ past y) (stationary ω)) z *
        killedTerminal H (Real.log T) ν I z ∂stationary ω := by
  classical
  let E := historySet past
  let D := killedSet H (Real.log T) I
  let G : P × N → State × N := Prod.map (shift (delta H) ∘ y) id
  let hKill : State → ℝ≥0∞ := killedTerminal H (Real.log T) ν I
  have hE : MeasurableSet E := measurable_wallCheck 0 1 1 past hPast
  have hD : MeasurableSet D := measurableSet_killedSet H _ I hI
  have hg : Measurable G := ((measurable_shift _).comp hy).prodMap measurable_id
  have hK : Measurable hKill := measurable_killedTerminal H _ ν I hI
  have hLaw : historyLaw μ past y ≤ stationary ω := by
    rw [← hStat]
    exact historyLaw_le μ past hy
  haveI : IsFiniteMeasure (historyLaw μ past y) := by unfold historyLaw; infer_instance
  have hw : (stationary ω).withDensity (earlyWeight (historyLaw μ past y) (stationary ω)) =
      historyLaw μ past y := withDensity_earlyWeight hLaw
  have htransition : (μ.restrict E).map (shift (delta H) ∘ y) =
      (stationary ω).withDensity
        (shiftedWeight (delta H) (earlyWeight (historyLaw μ past y) (stationary ω))) := by
    rw [← Measure.map_map (measurable_shift _) hy]
    change (historyLaw μ past y).map (shift (delta H)) = _
    calc
      (historyLaw μ past y).map (shift (delta H)) =
          ((stationary ω).withDensity (earlyWeight (historyLaw μ past y) (stationary ω))).map
            (shift (delta H)) := congrArg (Measure.map (shift (delta H))) hw.symm
      _ = _ := shifted_weighted_measure _ _ (measurable_earlyWeight _ _)
  calc
    (μ.prod ν) (originalEvent H T past y I) =
        (μ.prod ν) ((E ×ˢ (univ : Set N)) ∩ G ⁻¹' D) := by
      apply measure_congr
      filter_upwards [hCt, hEnd] with q hc he
      apply propext
      change (∀ r ∈ Icc 0 T, original H (past q.1) (y q.1) (I q.2) r ≤ 1) ↔
        q ∈ (E ×ˢ (univ : Set N)) ∩ G ⁻¹' D
      simpa [E, D, G, historySet, killedSet] using
        original_wall_split H hσ (past q.1) (y q.1) (I q.2)
          (hJoin q.1) (hOrigin q.2) hT hc he
    _ = ((μ.restrict E).prod ν) (G ⁻¹' D) := by
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply (hg hD), inter_comm]
    _ = (((μ.restrict E).map (shift (delta H) ∘ y)).prod ν) D := by
      rw [← Measure.map_apply hg hD, ← Measure.map_prod_map _ _
        ((measurable_shift _).comp hy) measurable_id, Measure.map_id]
    _ = ∫⁻ z, hKill z ∂((μ.restrict E).map (shift (delta H) ∘ y)) := by
      rw [← lintegral_indicator_one hD,
        lintegral_prod _ (measurable_one.indicator hD).aemeasurable]
      rfl
    _ = _ := by
      rw [htransition, lintegral_withDensity_eq_lintegral_mul _
        (measurable_shiftedWeight _ (measurable_earlyWeight _ _)) hK]
      rfl

end Transfer

#print axioms map_normal_shift
#print axioms shifted_weighted_measure
#print axioms shiftedWeight_memLp
#print axioms original_persistence_eq_shifted_kill

end PositiveHurstFBM
