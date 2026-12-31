import SemidiskLipschitzProductInterval
import SemidiskPolarTestIntegral
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem lip_smooth_compact_IBP {A F:ℝ→ℝ} {C:NNReal} (hA:LipschitzWith C A)
    (hF:ContDiff ℝ ∞ F) {a b:ℝ} (hab:a<b) (hs:tsupport F⊆Ioo a b):
    (∫ r,deriv A r*F r+A r*deriv F r)=0 := by
  obtain ⟨D,hD⟩:=smooth_interval_lip (hF.of_le (by simp)) a b
  obtain ⟨K,hK⟩:=lip_product_interval hA.lipschitzOnWith hD
  let G:=fun r:ℝ=>A r*F r
  let P:=fun r:ℝ=>G (projIcc a b hab.le r)
  have hP:LipschitzWith K P:=by
    intro r t
    exact (hK (projIcc a b hab.le r).2 (projIcc a b hab.le t).2).trans
      (mul_le_mul_left' (by simpa only [ENNReal.coe_one,one_mul] using LipschitzWith.projIcc hab.le r t) _)
  have hPG (r:ℝ) (hr:r∈Icc a b):P r=G r:=by simp [P,projIcc_of_mem hab.le hr]
  have hEnds: F a=0 ∧ F b=0:=⟨notMem_tsupport_iff_eventuallyEq.mp (fun H=>lt_irrefl a (hs H).1) |>.self_of_nhds,
    notMem_tsupport_iff_eventuallyEq.mp (fun H=>lt_irrefl b (hs H).2) |>.self_of_nhds⟩
  have H:=lipschitz_integral_lineDeriv_FTC hP hab.le
  rw [hPG a ⟨le_rfl,hab.le⟩,hPG b ⟨hab.le,le_rfl⟩] at H
  simp [G,hEnds.1,hEnds.2] at H
  rw [intervalIntegral.integral_of_le hab.le,←restrict_Ioo_eq_restrict_Ioc] at H
  have hE:∀ᵐ r ∂volume.restrict (Ioo a b),lineDeriv ℝ P r 1=deriv A r*F r+A r*deriv F r:=by
    filter_upwards [(hA.ae_differentiableAt (μ:=volume)).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with r hr hri
    have hD:HasDerivAt G (deriv A r*F r+A r*deriv F r) r:=
      hr.hasDerivAt.mul ((hF.differentiable (by simp) _).hasDerivAt)
    have hD':HasDerivAt P (deriv A r*F r+A r*deriv F r) r:=by
      apply hD.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hri.1 hri.2] with t ht
      exact hPG t ⟨ht.1.le,ht.2.le⟩
    simpa using hD'.hasFDerivAt.hasLineDerivAt (1:ℝ) |>.lineDeriv
  rw [integral_congr_ae hE] at H
  rw [←H,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr:r∈Ioo a b
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr]
    have h0:r∉tsupport F:=fun h=>hr (hs h)
    have hF0:F r=0:=notMem_tsupport_iff_eventuallyEq.mp h0 |>.self_of_nhds
    have hD0:deriv F r=0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>h0 (actual_deriv_tsupport_subset _ h)) |>.self_of_nhds
    simp [hF0,hD0]

#print axioms lip_smooth_compact_IBP
end SemidiskPhysical
