import SylvesterSliceContinuity
import SylvesterEqualMass

open Set MeasureTheory intervalIntegral
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle
namespace NormalBody
variable (K : NormalBody)

theorem width_positive {t : ℝ} (ht : t ∈ Ico 0 K.height) : 0 < K.width t := by
  obtain ⟨x,hx⟩ := K.top_attained
  let q := t/K.height
  have hq : q ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 K.height_pos.le, (div_lt_one K.height_pos).2 ht.2⟩
  have hp := div_mul_cancel₀ t K.height_pos.ne'
  have hA := (K.floor 0).mpr ⟨le_rfl,zero_le_one⟩
  have hB := (K.floor 1).mpr ⟨zero_le_one,le_rfl⟩
  have hL := K.convex hA hx (sub_nonneg.mpr hq.2.le) hq.1 (show 1-q+q=1 by ring)
  have hR := K.convex hB hx (sub_nonneg.mpr hq.2.le) hq.1 (show 1-q+q=1 by ring)
  have h₁ : q*x ∈ K.slice t := by
    change (q*x,t) ∈ K.carrier
    have he : (1-q) • ((0,0):Plane)+q • (x,K.height)=(q*x,t) := by
      apply Prod.ext <;> simp [q] <;> simpa [q] using hp
    exact he ▸ hL
  have h₂ : (1-q)+q*x ∈ K.slice t := by
    change (1-q+q*x,t) ∈ K.carrier
    have he : (1-q) • ((1,0):Plane)+q • (x,K.height)=(1-q+q*x,t) := by
      apply Prod.ext <;> simp [q] <;> simpa [q] using hp
    exact he ▸ hR
  rw [(K.endpoints ⟨ht.1,ht.2.le⟩).2.2] at h₁ h₂
  dsimp [width]
  linarith [h₁.1,h₂.2,hq.2]

theorem width_zero : K.width 0 = 1 := by
  have hZ : K.slice 0 = Icc 0 1 := by ext x; exact K.floor x
  have he := (K.endpoints ⟨le_rfl,K.height_pos.le⟩).2.2
  rw [hZ] at he
  have hL : K.left 0 = 0 := by
    have h₁ : K.left 0 ≤ 0 := (he ▸ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).1
    have hl := (K.endpoints ⟨le_rfl,K.height_pos.le⟩).1
    rw [hZ] at hl
    exact le_antisymm h₁ hl.1
  have hR : K.right 0 = 1 := by
    have h₁ : 1 ≤ K.right 0 := (he ▸ (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).2
    have hr := (K.endpoints ⟨le_rfl,K.height_pos.le⟩).2.1
    rw [hZ] at hr
    exact le_antisymm hr.2 h₁
  simp [width,hL,hR]

def slab (a b : ℝ) : Set Plane := K.carrier ∩ {p | p.2 ∈ Ioc a b}

theorem slab_volume {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ K.height) :
    volume (K.slab a b) = ENNReal.ofReal (∫ y in a..b, K.extendedWidth y) := by
  have hmeas : MeasurableSet (K.slab a b) := K.compact.isClosed.measurableSet.inter
    (measurableSet_Ioc.preimage measurable_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hsplit (y : ℝ) :
      volume ((fun x : ℝ => (x,y)) ⁻¹' K.slab a b) =
        (Ioc a b).indicator (fun y => ENNReal.ofReal (K.extendedWidth y)) y := by
    by_cases hy : y ∈ Ioc a b
    · have ht : y ∈ Icc 0 K.height := ⟨ha.trans hy.1.le,hy.2.trans hb⟩
      have e : (fun x : ℝ => (x,y)) ⁻¹' K.slab a b = K.slice y := by ext x; change ((x,y) ∈ K.carrier ∧ y ∈ Ioc a b) ↔ (x,y) ∈ K.carrier; simp [hy]
      rw [e,(K.endpoints ht).2.2,Real.volume_Icc,indicator_of_mem hy,K.extendedWidth_eq ht]
      rfl
    · have e : (fun x : ℝ => (x,y)) ⁻¹' K.slab a b = ∅ := by ext x; change ((x,y) ∈ K.carrier ∧ y ∈ Ioc a b) ↔ False; simp [hy]
      rw [e,measure_empty,indicator_of_notMem hy]
  simp_rw [hsplit]
  rw [lintegral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hab]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (K.extendedWidth_continuous.intervalIntegrable a b).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have ht : y ∈ Icc 0 K.height := ⟨ha.trans hy.1.le,hy.2.trans hb⟩
    rw [K.extendedWidth_eq ht]
    exact K.width_nonneg _ ht

theorem floorLine_volume_zero : volume {p : Plane | p.2 = 0} = 0 :=
  sameHeight_null (0,0)

theorem total_width_integral : capArea K.extendedWidth K.height 0 = 1 := by
  have h : volume (K.slab 0 K.height) = volume K.carrier := by
    apply measure_congr
    have aeG : ∀ᵐ p ∂(volume : Measure Plane), p.2 ≠ 0 := by
      exact ae_iff.mpr (by simpa using floorLine_volume_zero)
    filter_upwards [aeG] with p hp
    apply propext
    change p ∈ K.slab 0 K.height ↔ p ∈ K.carrier
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h,lt_of_le_of_ne (K.heightBounds h).1 hp.symm, (K.heightBounds h).2⟩
  rw [K.slab_volume le_rfl K.height_pos.le le_rfl,K.normalized] at h
  change ENNReal.ofReal (capArea K.extendedWidth K.height 0) = 1 at h
  exact (ENNReal.ofReal_eq_one).mp h

theorem cap_positive {t : ℝ} (ht : t ∈ Ico 0 K.height) :
    0 < capArea K.extendedWidth K.height t := by
  unfold capArea
  rw [intervalIntegral.integral_of_le ht.2.le]
  have hKint : Integrable K.extendedWidth ((volume : Measure ℝ).restrict (Ioc t K.height)) :=
    (K.extendedWidth_continuous.intervalIntegrable _ _).1
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc t K.height)] K.extendedWidth := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [K.extendedWidth_eq ⟨ht.1.trans hy.1.le,hy.2⟩]
    exact K.width_nonneg _ ⟨ht.1.trans hy.1.le,hy.2⟩
  apply (integral_pos_iff_support_of_nonneg_ae hnn hKint).2
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioo t K.height ⊆ Function.support K.extendedWidth from ?_))
  · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.2)
  · intro y hy
    rw [Function.mem_support,K.extendedWidth_eq ⟨ht.1.trans hy.1.le,hy.2.le⟩]
    exact (K.width_positive ⟨ht.1.trans hy.1.le,hy.2⟩).ne'

theorem actual_equal_mass_bound {z : ℝ} (hz : z ∈ Ico 0 K.height) :
    2*Real.sqrt (capArea K.extendedWidth K.height z)*
      (1-Real.sqrt (capArea K.extendedWidth K.height z)) ≤ z*K.width z := by
  rw [← K.extendedWidth_eq ⟨hz.1,hz.2.le⟩]
  apply equal_mass_bound K.extendedWidth_continuous _ _ hz.1 hz.2.le _ K.total_width_integral
  · exact K.width_concave.congr fun t ht => (K.extendedWidth_eq ht).symm
  · exact fun t ht => K.extendedWidth_eq ht ▸ K.width_nonneg t ht
  · exact fun t ht => K.cap_positive ⟨ht.1,ht.2.trans_lt hz.2⟩
end NormalBody
end SylvesterTriangle
