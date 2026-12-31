import EndoCosineSeparation
import EndoRectGraphInjective
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoRectClamp {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (z : ℝ×ℝ) : EndoRectCompact a b :=
  ⟨(max 0 (min a z.1), max 0 (min b z.2)),
   ⟨⟨le_max_left _ _,max_le ha (min_le_left _ _)⟩,⟨le_max_left _ _,max_le hb (min_le_left _ _)⟩⟩⟩

theorem endo_rectClamp_cont {a b : ℝ} (ha : 0≤a) (hb : 0≤b) : Continuous (endoRectClamp ha hb) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : ℝ×ℝ => (max 0 (min a z.1),max 0 (min b z.2)))
  fun_prop

theorem endo_rectClamp_apply {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (z : EndoRectCompact a b) :
    endoRectClamp ha hb z.val=z := by
  apply Subtype.ext
  apply Prod.ext
  · change max 0 (min a z.val.1)=z.val.1
    rw [min_eq_right z.property.1.2,max_eq_right z.property.1.1]
  · change max 0 (min b z.val.2)=z.val.2
    rw [min_eq_right z.property.2.2,max_eq_right z.property.2.1]

def endoCompactExtend {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (f : C(EndoRectCompact a b,ℝ)) : ℝ×ℝ→ℝ := f ∘ endoRectClamp ha hb

theorem endo_compactExtend_cont {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (f : C(EndoRectCompact a b,ℝ)) :
    Continuous (endoCompactExtend ha hb f) := f.continuous.comp (endo_rectClamp_cont ha hb)

def endoCompactLpLinear {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    C(EndoRectCompact a b,ℝ) →ₗ[ℝ] EndoRectL2 a b where
  toFun f := (endo_rect_cont_memLp (endo_compactExtend_cont ha hb f)).toLp (endoCompactExtend ha hb f)
  map_add' f g := rfl
  map_smul' c f := rfl

instance (a b : ℝ) : IsFiniteMeasure (endoRectVolume a b) := by
  unfold endoRectVolume
  infer_instance

theorem endo_compactLp_norm_sq {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (f : C(EndoRectCompact a b,ℝ)) :
    ‖endoCompactLpLinear ha hb f‖^2 ≤ ‖f‖^2*((endoRectVolume a b) univ).toReal := by
  change ‖(endo_rect_cont_memLp (endo_compactExtend_cont ha hb f)).toLp (endoCompactExtend ha hb f)‖^2 ≤ _
  rw [endo_memLp_norm_sq]
  have H : (∫ z,(endoCompactExtend ha hb f z)^2 ∂endoRectVolume a b) ≤
      ∫ _ : ℝ×ℝ,‖f‖^2 ∂endoRectVolume a b := by
    apply integral_mono (endo_rect_cont_integrable ((endo_compactExtend_cont ha hb f).pow 2)) (integrable_const _)
    intro z
    unfold endoCompactExtend
    simp only [Function.comp_apply]
    have HH := ContinuousMap.norm_coe_le_norm f (endoRectClamp ha hb z)
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) HH 2
  simpa [integral_const, smul_eq_mul, mul_comm] using H

def endoCompactLp {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    C(EndoRectCompact a b,ℝ) →L[ℝ] EndoRectL2 a b :=
  (endoCompactLpLinear ha hb).mkContinuous (Real.sqrt ((endoRectVolume a b) univ).toReal) (fun f => by
    have H := endo_compactLp_norm_sq ha hb f
    have h := Real.sq_sqrt (ENNReal.toReal_nonneg : 0≤((endoRectVolume a b) univ).toReal)
    apply (le_of_sq_le_sq _ (by positivity))
    rw [mul_pow,h,mul_comm]
    exact H)

theorem endo_rect_ae_compact (a b : ℝ) :
    ∀ᵐ z ∂endoRectVolume a b,z ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b := by
  unfold endoRectVolume
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem endo_compactLp_restrict {a b : ℝ} (ha : 0≤a) (hb : 0≤b) {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    endoCompactLp ha hb ⟨fun z => f z.val,hc.comp continuous_subtype_val⟩ =
      (endo_rect_cont_memLp hc).toLp f := by
  change (endo_rect_cont_memLp (endo_compactExtend_cont ha hb _)).toLp (endoCompactExtend ha hb ⟨fun z => f z.val,hc.comp continuous_subtype_val⟩) = _
  apply (MemLp.toLp_eq_toLp_iff _ _).2
  filter_upwards [endo_rect_ae_compact a b] with z hz
  have H := endo_rectClamp_apply ha hb (⟨z,hz⟩ : EndoRectCompact a b)
  change f (endoRectClamp ha hb z).val=f z
  rw [H]
#print axioms endo_compactLp_norm_sq
#print axioms endo_compactLp_restrict
end EndoConnected
