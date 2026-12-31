import SemidiskActualRoofWeight
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

theorem actualRoofWeight_support_AE {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    ∀ᵐ t ∂(volume:Measure ℝ),t∉roofTrim e→actualRoofWeight ho hb hn hconv u hu P e t=0 := by
  let ρ:=curveSurfacePullback (actualRoofCurve P e) (actualRoofAbscissa P) (roofTrim e)
  obtain ⟨hInt,hE⟩:=curve_density_integral (I:=roofTrim e) isCompact_Icc (roofCurve_lip P he) (roofAbscissa_measurable P)
    (fun x hx=>roofCurve_inv P hx)
  have H:=curveSurfacePullback_upper (I:=roofTrim e) isCompact_Icc (roofCurve_lip P he) (roofAbscissa_measurable P) (fun x hx=>roofCurve_inv P hx)
  have hz:ρ (roofTrim e)ᶜ=0:=by
    have hh:=H (roofTrim e)ᶜ
    change ρ (roofTrim e)ᶜ≤_ at hh
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (show MeasurableSet (roofTrim e)ᶜ from measurableSet_Icc.compl),compl_inter_self,measure_empty,mul_zero] at hh
    exact le_antisymm hh bot_le
  have h0:(∫ t in (roofTrim e)ᶜ,(ρ.rnDeriv volume t).toReal)=0:=by
    rw [hE _ (show MeasurableSet (roofTrim e)ᶜ from measurableSet_Icc.compl),hz,ENNReal.toReal_zero]
  have hAe:∀ᵐ t ∂volume.restrict (roofTrim e)ᶜ,(ρ.rnDeriv volume t).toReal=0:=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _=>ENNReal.toReal_nonneg)) hInt.integrableOn).mp h0
  rw [ae_restrict_iff' (show MeasurableSet (roofTrim e)ᶜ from measurableSet_Icc.compl)] at hAe
  filter_upwards [hAe] with t ht hNot
  unfold actualRoofWeight
  change (ρ.rnDeriv volume t).toReal*_=_
  rw [ht hNot,zero_mul]

#print axioms actualRoofWeight_support_AE
end SemidiskPhysical
