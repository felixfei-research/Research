import MottRadical
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Topology Filter
open scoped ENNReal
namespace MottCoefficient

def window (δ : ℝ) : Set (ℝ×ℝ) :=
  {z | 0<z.1 ∧ z.2<0 ∧ z.1-z.2∈Ioc δ 1}

noncomputable def unweightedStrip (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, (window δ).indicator (fun z=>ENNReal.ofReal (z.1-z.2)) z ∂
    ((volume : Measure ℝ).prod volume)

theorem window_meas (δ : ℝ) : MeasurableSet (window δ) := by
  change MeasurableSet ({z : ℝ×ℝ | 0<z.1} ∩ ({z | z.2<0} ∩
    (fun z : ℝ×ℝ=>z.1-z.2) ⁻¹' Ioc δ 1))
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      ((measurable_fst.sub measurable_snd) measurableSet_Ioc))

theorem physical_strip_integral {δ : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) :
    unweightedStrip δ=ENNReal.ofReal ((1-δ^3)/3) := by
  let F := (window δ).indicator (fun z : ℝ×ℝ=>ENNReal.ofReal (z.1-z.2))
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp
    (measurable_fst.sub measurable_snd)).indicator (window_meas δ)
  let G := fun z : ℝ×ℝ => F (z.1,z.1-z.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
  change (∫⁻ z,F z ∂(volume : Measure ℝ).prod volume)=_
  rw [lintegral_prod F hF.aemeasurable]
  have hg (x : ℝ) : (∫⁻ y,F (x,y))=(∫⁻ D,G (x,D)) := by
    have hFx : Measurable (fun y : ℝ=>F (x,y)) := hF.comp (measurable_const.prodMk measurable_id)
    have deriv : ∀ y : ℝ,HasDerivAt (fun y : ℝ=>x-y) (-1) y := fun y => by
      simpa using (hasDerivAt_const y x).sub (hasDerivAt_id y)
    have hinj : InjOn (fun y : ℝ=>x-y) univ := fun a _ b _ h => by linarith
    have hsu : (fun y : ℝ=>x-y) '' univ = univ :=
      Set.image_univ_of_surjective (fun b=>⟨x-b,sub_sub_cancel _ _⟩)
    have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun y _=>(deriv y).hasDerivWithinAt) hinj (fun y=>F (x,y))
    rw [hsu] at h
    simpa [G] using h
  simp_rw [hg]
  rw [←lintegral_prod G hG.aemeasurable, lintegral_prod_symm G hG.aemeasurable]
  have hGslice (D : ℝ) : (∫⁻ x,G (x,D)) =
      (Ioc δ 1).indicator (fun D=>ENNReal.ofReal (D^2)) D := by
    have hg_eq (x : ℝ) : F (x,x-D) =
        if D∈Ioc δ 1 then (Ioo 0 D).indicator (fun _=>ENNReal.ofReal D) x else 0 := by
      dsimp [F,window]
      by_cases h : D∈Ioc δ 1
      · rw [if_pos h]
        by_cases H : x∈Ioo 0 D
        · have H' : (x,x-D)∈{z : ℝ×ℝ | 0<z.1 ∧ z.2 < 0 ∧ z.1-z.2∈Ioc δ 1} :=
            ⟨H.1,sub_neg.mpr H.2,by simpa only [sub_sub_cancel] using h⟩
          rw [indicator_of_mem H',indicator_of_mem H]
          simp
        · have H' : (x,x-D)∉{z : ℝ×ℝ | 0<z.1 ∧ z.2<0 ∧ z.1-z.2∈Ioc δ 1} :=
            fun HH=>H ⟨HH.1,sub_neg.mp HH.2.1⟩
          rw [indicator_of_notMem H',indicator_of_notMem H]
      · rw [if_neg h]
        apply indicator_of_notMem
        intro H
        exact h (by simpa only [sub_sub_cancel] using H.2.2)
    by_cases h : D∈Ioc δ 1
    · simp only [G,hg_eq,if_pos h,indicator_of_mem h]
      rw [lintegral_indicator measurableSet_Ioo]
      simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
      rw [←ENNReal.ofReal_mul (hδ.trans h.1.le),pow_two]
    · simp [G,hg_eq,h]
  simp_rw [hGslice]
  rw [lintegral_indicator measurableSet_Ioc,←ofReal_integral_eq_lintegral_ofReal]
  · rw [←intervalIntegral.integral_of_le hδ1,integral_pow]
    norm_num
  · exact (continuous_id.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact Eventually.of_forall (fun _=>sq_nonneg _)

end MottCoefficient
