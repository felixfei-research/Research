import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set
open scoped ENNReal
namespace HardyCanonical

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev WienerPath (d : ℕ) := C(ℝ, Space d)

noncomputable instance (d : ℕ) : MeasurableSpace (WienerPath d) := borel _
instance (d : ℕ) : BorelSpace (WienerPath d) := ⟨rfl⟩

noncomputable def displacement {d : ℕ} (z : Space d) (ω : WienerPath d) (s : ℝ) : Space d :=
  z + ω s

theorem displacement_continuous (d : ℕ) :
    Continuous (fun p : (Space d × WienerPath d) × ℝ => displacement p.1.1 p.1.2 p.2) := by
  exact (continuous_fst.fst).add ((continuous_fst.snd).eval continuous_snd)

noncomputable def inverseSquare {d : ℕ} (x : Space d) : ℝ≥0∞ :=
  (ENNReal.ofReal (‖x‖^2))⁻¹

theorem inverseSquare_measurable (d : ℕ) : Measurable (inverseSquare (d:=d)) := by
  exact ((continuous_norm.measurable.pow_const (2:ℕ)).ennreal_ofReal).inv

noncomputable def exposure {d : ℕ} (a : ℝ) (t : ℝ) (z : Space d) (ω : WienerPath d) : ℝ≥0∞ :=
  ∫⁻ s, if s ∈ Ioc 0 t then ENNReal.ofReal (a^2) * inverseSquare (displacement z ω s) else 0

theorem exposure_integrand_measurable (d : ℕ) (a : ℝ) :
    Measurable (fun p : (ℝ × (Space d × WienerPath d)) × ℝ =>
      if p.2 ∈ Ioc 0 p.1.1 then ENNReal.ofReal (a^2) * inverseSquare
        (displacement p.1.2.1 p.1.2.2 p.2) else 0) := by
  have he : MeasurableSet {p : (ℝ × (Space d × WienerPath d)) × ℝ | p.2 ∈ Ioc 0 p.1.1} := by
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hD : Measurable (fun p : (ℝ × (Space d × WienerPath d)) × ℝ =>
      displacement p.1.2.1 p.1.2.2 p.2) :=
    (displacement_continuous d).measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  exact Measurable.ite he ((inverseSquare_measurable d).comp hD |>.const_mul _) measurable_const

theorem exposure_measurable (d : ℕ) (a : ℝ) :
    Measurable (fun p : ℝ × (Space d × WienerPath d) => exposure a p.1 p.2.1 p.2.2) :=
  (exposure_integrand_measurable d a).lintegral_prod_right' (ν := volume)

noncomputable def sameAction {d : ℕ} (a : ℝ) (t : ℝ) (z : Space d) (ω : WienerPath d) : ℝ :=
  (exposure a t z ω).toReal

noncomputable def exponentialMean {d : ℕ} (μ : Measure (WienerPath d)) (a t : ℝ) (z : Space d) : ℝ :=
  ∫ ω, Real.exp (sameAction a t z ω) ∂μ

noncomputable def firstMean {d : ℕ} (μ : Measure (WienerPath d)) (a t : ℝ) (z : Space d) : ℝ :=
  ∫ ω, sameAction a t z ω ∂μ

theorem canonical_means_measurable (d : ℕ) (μ : Measure (WienerPath d)) [SFinite μ] (a : ℝ) :
    Measurable (fun p : ℝ × Space d => exponentialMean μ a p.1 p.2) ∧
    Measurable (fun p : ℝ × Space d => firstMean μ a p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × Space d) × WienerPath d => sameAction a p.1.1 p.1.2 p.2) :=
    ((exposure_measurable d a).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).ennreal_toReal
  exact ⟨(hm.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable⟩

theorem canonical_first_tonelli {d : ℕ} (μ : Measure (WienerPath d)) [SFinite μ]
    (a t : ℝ) (z : Space d)
    (hfin : ∀ᵐ ω ∂μ, exposure a t z ω < ⊤) :
    firstMean μ a t z =
      (∫⁻ s, if s ∈ Ioc 0 t then
        ∫⁻ ω, ENNReal.ofReal (a^2) * inverseSquare (displacement z ω s) ∂μ else 0).toReal := by
  let f := fun p : WienerPath d × ℝ => if p.2 ∈ Ioc 0 t then
    ENNReal.ofReal (a^2) * inverseSquare (displacement z p.1 p.2) else 0
  have hm : Measurable f :=
    (exposure_integrand_measurable d a).comp ((measurable_const.prodMk
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have hM : Measurable (fun ω => exposure a t z ω) := hm.lintegral_prod_right'
  unfold firstMean sameAction
  rw [integral_toReal hM.aemeasurable hfin]
  congr 1
  calc
    _ = ∫⁻ s, ∫⁻ ω, f (ω,s) ∂μ := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      by_cases h : s ∈ Ioc 0 t
      · rw [if_pos h]
        apply lintegral_congr
        intro ω
        exact if_pos h
      · rw [if_neg h]
        have he : (fun ω => f (ω,s)) = fun _ => (0:ℝ≥0∞) := funext fun _ => if_neg h
        rw [he, lintegral_zero]

noncomputable def diagonalZero {d : ℕ} (F : Space d → ℝ) (z : Space d) : ℝ :=
  if z = 0 then 0 else F z

theorem diagonalZero_measurable {d : ℕ} {F : Space d → ℝ} (hf : Measurable F) :
    Measurable (diagonalZero F) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const hf

theorem diagonalZero_difference_ae {d : ℕ} (F : Space d → ℝ) (x : Space d)
    [NoAtoms (volume : Measure (Space d))] :
    (fun y => diagonalZero F (x-y)) =ᵐ[volume] fun y => F (x-y) := by
  have h := (countable_singleton x).ae_notMem (volume : Measure (Space d))
  filter_upwards [h] with y hy
  have hxy : x-y ≠ 0 := fun h => hy (sub_eq_zero.mp h).symm
  simp [diagonalZero,hxy]

end HardyCanonical
