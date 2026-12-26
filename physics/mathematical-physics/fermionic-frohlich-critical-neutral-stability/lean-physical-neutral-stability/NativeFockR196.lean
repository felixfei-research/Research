import NativeFockR195
noncomputable section
set_option maxHeartbeats 2300000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

theorem physical_shifted_coulomb_schwartz_integrable (a:PhysSpace)(f:𝓢(PhysSpace,ℂ)):
    Integrable (fun y=>physicalCoulombField a y•f y) volume:=by
  let g:=physicalSchwartzTranslate a f
  have H:= (physical_riesz_schwartz_complex_integrable g 2 (by norm_num) (by norm_num)).smul (physicalCoulombConstant:ℂ)
  have HM:MeasurePreserving (fun y:PhysSpace=>y-a) volume volume:=by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure PhysSpace) (-a)
  have H':Integrable (fun y:PhysSpace=>(physicalCoulombConstant:ℂ)•
      ((physicalRieszWeight 2 (y-a):ℂ)*g (y-a))) volume:=HM.integrable_comp_of_integrable H
  refine H'.congr (Eventually.of_forall (fun y=>?_))
  change (physicalCoulombConstant:ℂ)•((physicalRieszWeight 2 (y-a):ℂ)*physicalSchwartzTranslate a f (y-a))=physicalCoulombField a y•f y
  rw [physical_schwartz_translate_apply,sub_add_cancel]
  unfold physicalCoulombField physicalCoulombConstant physicalRieszWeight
  rw [Complex.real_smul,Complex.ofReal_mul]
  simp only [smul_eq_mul,mul_assoc]

theorem physical_momentum_coulomb_schwartz_integrable (a:PhysSpace)(f:𝓢(PhysSpace,ℂ)):
    Integrable (fun k=>starRingEnd ℂ (physicalMomentumCoulombKernel a k)*f k) volume:=by
  have H:Integrable (fun k=>physicalMomentumCoulombConstant*(physicalRieszWeight 1 k*‖f k‖)) volume:=
    (physical_riesz_schwartz_integrable f 1 (by norm_num) (by norm_num)).const_mul _
  apply H.mono'
  · unfold physicalMomentumCoulombKernel physicalRieszWeight
    exact (by fun_prop : Measurable (fun k=>starRingEnd ℂ ((physicalMomentumCoulombConstant*(‖k‖^1)⁻¹:ℝ) *
      Complex.exp (↑(-inner ℝ a k)*Complex.I))*f k)).aestronglyMeasurable
  · filter_upwards with k
    unfold physicalMomentumCoulombKernel
    rw [norm_mul,Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (by unfold physicalMomentumCoulombConstant;positivity) (physical_riesz_weight_nonneg 1 k)),Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one,mul_assoc,le_refl]

theorem physical_test_overlap_position_integrable {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))(hF:ContDiff ℝ SmoothOrder F.value)
    (hG:ContDiff ℝ SmoothOrder G.value)(X:ι→PhysSpace)(s:ι→Fin q)(a:PhysSpace):
    Integrable (fun y:PhysSpace=>physicalCoulombField a y•(∫z:Sector n,starRingEnd ℂ (F.value (X,z) s)*
      G.value (X,Fin.cons y z) s ∂ν n)) volume:=by
  let u:=physicalTestSpinSliceSchwartz F hF s X
  let g:=physicalTestSpinSliceSchwartz G hG s X
  let e:=physicalPhononFlatEquiv n
  let v:=g ∘ (physicalFlatSlot n).symm
  have hc:=physical_flat_slot_pullback_compact g (physical_test_spin_slice_compact G hG X s)
  let B:=physicalOverlapSchwartz u v (g.smooth'.comp (physical_flat_slot_inverse_smooth n)) hc
  apply (physical_shifted_coulomb_schwartz_integrable a B).congr
  filter_upwards with y
  congr 1
  rw [physical_overlap_schwartz_apply,←(physical_phonon_flat_preserving n).integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  unfold v
  change starRingEnd ℂ (u (e z))*g ((physicalFlatSlot n).symm (y,e z))=_
  rw [physical_scalar_slice_slot_read]
  change starRingEnd ℂ (F.value (X,e.symm (e z)) s)*G.value (X,Fin.cons y (e.symm (e z))) s=_
  rw [MeasurableEquiv.symm_apply_apply]

theorem physical_test_overlap_momentum_integrable {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))(hF:ContDiff ℝ SmoothOrder F.value)
    (hG:ContDiff ℝ SmoothOrder G.value)(X:ι→PhysSpace)(s:ι→Fin q)(a:PhysSpace):
    Integrable (fun k:PhysSpace=>starRingEnd ℂ (physicalMomentumCoulombKernel a k)*
      (∫p:Sector n,starRingEnd ℂ (physicalTestMomentumRaw F hF X p s)*
        physicalTestMomentumRaw G hG X (Fin.cons k p) s ∂ν n)) volume:=by
  let u:=physicalTestSpinSliceSchwartz F hF s X
  let g:=physicalTestSpinSliceSchwartz G hG s X
  let e:=physicalPhononFlatEquiv n
  let v:=g ∘ (physicalFlatSlot n).symm
  have hg:=physical_test_spin_slice_compact G hG X s
  have hc:=physical_flat_slot_pullback_compact g hg
  have hv:ContDiff ℝ SmoothOrder v:=g.smooth'.comp (physical_flat_slot_inverse_smooth n)
  let B:=physicalOverlapSchwartz u v hv hc
  apply (physical_momentum_coulomb_schwartz_integrable a (physicalMomentumSchwartz B)).congr
  filter_upwards with k
  congr 1
  change physicalMomentumSchwartz (physicalOverlapSchwartz u v hv hc) k=_
  rw [physical_overlap_momentum,←(physical_phonon_flat_preserving n).integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with p
  rw [show physicalMomentumSchwartz (physicalSpectatorMomentumSchwartz v hv hc k) (e p)=_
       from physical_flat_slot_momentum_iterated g hg k (e p)]
  unfold physicalTestMomentumRaw
  rw [physical_flat_slot_inverse_apply,MeasurableEquiv.symm_apply_apply]

theorem physical_test_overlap_inner_integrable {q n:ℕ}
    (F:PhysicalSectorTest ι q n)(G:PhysicalSectorTest ι q (n+1))(hF:ContDiff ℝ SmoothOrder F.value)
    (hG:ContDiff ℝ SmoothOrder G.value)(X:ι→PhysSpace)(s:ι→Fin q)(y:PhysSpace):
    Integrable (fun z:Sector n=>starRingEnd ℂ (F.value (X,z) s)*G.value (X,Fin.cons y z) s) (ν n):=by
  let u:=physicalTestSpinSliceSchwartz F hF s X
  let g:=physicalTestSpinSliceSchwartz G hG s X
  let e:=physicalPhononFlatEquiv n
  let v:=g ∘ (physicalFlatSlot n).symm
  have hg:=physical_test_spin_slice_compact G hG X s
  have hc:=physical_flat_slot_pullback_compact g hg
  have hv:ContDiff ℝ SmoothOrder v:=g.smooth'.comp (physical_flat_slot_inverse_smooth n)
  have hI:Integrable (fun z:FlatPhonon n=>starRingEnd ℂ (u z)*v (y,z)) volume:=
    ((Complex.continuous_conj.comp u.continuous).mul (hv.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (physical_smooth_slice_compact v hc y).mul_left
  apply ((physical_phonon_flat_preserving n).integrable_comp_of_integrable hI).congr
  filter_upwards with z
  change starRingEnd ℂ (u (e z))*g ((physicalFlatSlot n).symm (y,e z))=_
  rw [physical_scalar_slice_slot_read]
  change starRingEnd ℂ (F.value (X,e.symm (e z)) s)*G.value (X,Fin.cons y (e.symm (e z))) s=_
  rw [MeasurableEquiv.symm_apply_apply]

end NeutralFrohlichFock
