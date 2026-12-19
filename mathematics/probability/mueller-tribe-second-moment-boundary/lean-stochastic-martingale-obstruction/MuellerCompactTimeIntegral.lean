import MuellerTimePairLaw

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section
variable {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]

theorem compact_kernel_support_integrals
    (m : Measure S) (ν : S → Measure Y) (hν : Measurable ν)
    (K : Set Y) (hK : MeasurableSet K) (hMass : (m.bind ν) K < ⊤)
    (f : Y → ℝ) (hf : Measurable f) (hsupp : Function.support f ⊆ K)
    (C : ℝ) (hBound : ∀ y, ‖f y‖ ≤ C) :
    Integrable f (m.bind ν) ∧ (∀ᵐ s ∂m, Integrable f (ν s)) ∧
      Integrable (fun s => ∫ y,f y ∂ν s) m ∧
      (∫ y,f y ∂m.bind ν) = ∫ s,∫ y,f y ∂ν s ∂m := by
  have hBound' : (∫⁻ y, ‖f y‖ₑ ∂m.bind ν) < ⊤ := by
    calc
      _ ≤ ∫⁻ y,K.indicator (fun _ => ENNReal.ofReal C) y ∂m.bind ν := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ K
        · rw [Set.indicator_of_mem hy]
          change ‖f y‖ₑ ≤ _
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (hBound y)
        · have hfy : f y = 0 := by
            by_contra hfalse
            exact hy (hsupp hfalse)
          simp [Set.indicator_of_notMem hy,hfy]
      _ = ENNReal.ofReal C * (m.bind ν) K := by rw [lintegral_indicator hK]; simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass
  have hFin : (∫⁻ s,∫⁻ y,‖f y‖ₑ ∂ν s ∂m) < ⊤ := by
    rwa [← Measure.lintegral_bind hν.aemeasurable hf.enorm.aemeasurable]
  have hN : Measurable fun s => ∫⁻ y,‖f y‖ₑ ∂ν s :=
    (Measure.measurable_lintegral hf.enorm).comp hν
  have hA : ∀ᵐ s ∂m, Integrable f (ν s) := by
    filter_upwards [ae_lt_top hN hFin.ne] with s hs
    exact ⟨hf.aestronglyMeasurable,hs⟩
  have hi : Integrable f (m.bind ν) := ⟨hf.aestronglyMeasurable,hBound'⟩
  let G : S → ℝ := fun s =>
    (∫⁻ y, ENNReal.ofReal (f y) ∂ν s).toReal -
    (∫⁻ y, ENNReal.ofReal (-f y) ∂ν s).toReal
  have hG : Measurable G :=
    (((Measure.measurable_lintegral hf.ennreal_ofReal).comp hν).ennreal_toReal).sub
      (((Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp hν).ennreal_toReal)
  have hEq : (fun s => ∫ y,f y ∂ν s) =ᵐ[m] G := by
    filter_upwards [hA] with s hs
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hs
  refine ⟨hi,hA,⟨hG.aestronglyMeasurable.congr hEq.symm, ?_⟩,mixture_integral_real m ν hν f hf hi⟩
  exact (lintegral_mono fun s => enorm_integral_le_lintegral_enorm _).trans_lt hFin

#print axioms compact_kernel_support_integrals
end
end MuellerMartingale
