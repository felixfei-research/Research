import XuBlockIteration
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

theorem measurable_parameter_interval {A : Type*} [MeasurableSpace A]
    {T : A → ℝ} (hT : Measurable T)
    {F : A × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun a => ∫ s in (0:ℝ)..T a, F (a,s)) := by
  have hf (I : A → Set ℝ) (hI : MeasurableSet {p : A × ℝ | p.2 ∈ I p.1}) :
      Measurable (fun a => ∫ s in I a, F (a,s)) := by
    have hh := (hF.indicator hI).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))
    have he (a : A) :
        (∫ s in I a, F (a,s)) =
        ∫ s, ({p : A × ℝ | p.2 ∈ I p.1}).indicator F (a,s) := by
      have hm : MeasurableSet (I a) := hI.preimage (measurable_const.prodMk measurable_id)
      rw [← integral_indicator hm]
      congr 1
    convert hh.measurable using 1
    funext a
    exact he a
  have h₁ : MeasurableSet {p : A × ℝ | p.2 ∈ Ioc (0 : ℝ) (T p.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hT.comp measurable_fst))
  have h₂ : MeasurableSet {p : A × ℝ | p.2 ∈ Ioc (T p.1) (0 : ℝ)} :=
    (measurableSet_lt (hT.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  exact (hf _ h₁).sub (hf _ h₂)


theorem measurable_physicalVelocity {A : Type*} [MeasurableSpace A] (δ : ℝ)
    {b T : A → ℝ} (hb : Measurable b) (hT : Measurable T)
    {B : A × ℝ → ℝ} (hB : Measurable B) :
    Measurable (fun a => physicalVelocity δ (b a) (fun s => B (a,s)) (T a)) := by
  unfold physicalVelocity tubeVelocityError
  apply Measurable.add
  · exact (Real.measurable_exp.comp (measurable_const.mul hT)).mul hb
  · apply Measurable.sub (hB.comp (measurable_id.prodMk hT))
    apply measurable_const.mul
    apply measurable_parameter_interval (F := fun p => Real.exp (-(δ/2)*(T p.1-p.2))*B p) hT
    exact (Real.measurable_exp.comp (measurable_const.mul
      ((hT.comp measurable_fst).sub measurable_snd))).mul hB

theorem measurable_physicalPosition {A : Type*} [MeasurableSpace A] (δ : ℝ)
    {a b T : A → ℝ} (ha : Measurable a) (hb : Measurable b) (hT : Measurable T)
    {B : A × ℝ → ℝ} (hB : Measurable B) :
    Measurable (fun z => physicalPosition δ (a z) (b z) (fun s => B (z,s)) (T z)) := by
  unfold physicalPosition
  apply Measurable.add
  · exact (Real.measurable_exp.comp (measurable_const.mul hT)).mul ha
  · apply measurable_parameter_interval (F := fun p => Real.exp (-(3*δ/2)*(T p.1-p.2))*
      physicalVelocity δ (b p.1) (fun s => B (p.1,s)) p.2) hT
    have hV := measurable_physicalVelocity δ (hb.comp measurable_fst) measurable_snd
      (B := fun p : (A × ℝ) × ℝ => B (p.1.1,p.2))
      (hB.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (Real.measurable_exp.comp (measurable_const.mul
      ((hT.comp measurable_fst).sub measurable_snd))).mul hV

end XuLargeN
