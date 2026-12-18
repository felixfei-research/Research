import SylvesterBenchmark
import SylvesterCapNormalize

open Set MeasureTheory intervalIntegral
open scoped ENNReal BigOperators
noncomputable section
namespace SylvesterTriangle
set_option maxHeartbeats 1500000

theorem boundary_graph_null (f : ℝ → ℝ) (hf : Measurable f) :
    (volume : Measure Plane) {p | p.1 = f p.2} = 0 := by
  have hm : MeasurableSet {p : Plane | p.1 = f p.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm hm]
  have e (y : ℝ) : ((fun x : ℝ => (x,y)) ⁻¹' {p : Plane | p.1 = f p.2}) = {f y} := rfl
  simp_rw [e,measure_singleton,lintegral_zero]

namespace NormalBody
variable (K : NormalBody)
theorem interiors_ae :
    ∀ᵐ p : Plane ∂volume.restrict K.carrier,
      p.2 ∈ Ioo 0 K.height ∧ p.1 ∈ Ioo (K.left p.2) (K.right p.2) := by
  let R (z : ℝ) := K.extendL z + K.extendedWidth z
  have hR : Continuous R := K.extendL_cont.add K.extendedWidth_continuous
  have h₀ : ∀ᵐ p : Plane ∂volume.restrict K.carrier, p.2 ≠ 0 :=
    (ae_mono Measure.restrict_le_self) (ae_iff.mpr (by simpa using sameHeight_null (0,0)))
  have hH : ∀ᵐ p : Plane ∂volume.restrict K.carrier, p.2 ≠ K.height :=
    (ae_mono Measure.restrict_le_self) (ae_iff.mpr (by simpa using sameHeight_null (0,K.height)))
  have hL : ∀ᵐ p : Plane ∂volume.restrict K.carrier, p.1 ≠ K.extendL p.2 :=
    (ae_mono Measure.restrict_le_self) (ae_iff.mpr (by simpa using boundary_graph_null _ K.extendL_cont.measurable))
  have hR' : ∀ᵐ p : Plane ∂volume.restrict K.carrier, p.1 ≠ R p.2 :=
    (ae_mono Measure.restrict_le_self) (ae_iff.mpr (by simpa using boundary_graph_null R hR.measurable))
  filter_upwards [h₀,hH,hL,hR',ae_restrict_mem K.compact.isClosed.measurableSet] with p h0 hH hL hR hK
  have hz : p.2 ∈ Icc 0 K.height := K.heightBounds hK
  have hlr : p.1 ∈ Icc (K.left p.2) (K.right p.2) := by
    rw [← (K.endpoints hz).2.2]
    exact hK
  rw [K.extendL_eq hz] at hL
  have e : R p.2 = K.right p.2 := by dsimp [R]; rw [K.extendL_eq hz,K.extendedWidth_eq hz]; simp [width]
  rw [e] at hR
  exact ⟨⟨lt_of_le_of_ne hz.1 h0.symm,lt_of_le_of_ne hz.2 hH⟩,
    ⟨lt_of_le_of_ne hlr.1 hL.symm,lt_of_le_of_ne hlr.2 hR⟩⟩

def baseline (y : ℝ) : ℝ :=
  Real.sqrt (capArea K.extendedWidth K.height y)*
    (1-Real.sqrt (capArea K.extendedWidth K.height y))

theorem baseline_continuous : Continuous K.baseline := by
  have hA : Continuous (capArea K.extendedWidth K.height) :=
    (show Differentiable ℝ _ from fun x => (tail_derivative K.extendedWidth_continuous _ x).differentiableAt).continuous
  exact (Real.continuous_sqrt.comp hA).mul (continuous_const.sub (Real.continuous_sqrt.comp hA))

theorem baseline_nonneg {y : ℝ} (hy : y ∈ Icc 0 K.height) : 0 ≤ K.baseline y := by
  have hA : capArea K.extendedWidth K.height y ≤ 1 := by
    rw [← K.total_width_integral]
    have hadd := integral_add_adjacent_intervals
      (show IntervalIntegrable K.extendedWidth volume 0 y from K.extendedWidth_continuous.intervalIntegrable _ _)
      (show IntervalIntegrable K.extendedWidth volume y K.height from K.extendedWidth_continuous.intervalIntegrable _ _)
    have hp : 0 ≤ ∫ t in 0..y, K.extendedWidth t := by
      apply intervalIntegral.integral_nonneg hy.1
      intro t ht
      rw [K.extendedWidth_eq ⟨ht.1,ht.2.trans hy.2⟩]
      exact K.width_nonneg _ ⟨ht.1,ht.2.trans hy.2⟩
    unfold capArea
    linarith
  exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (by simpa using Real.sqrt_le_sqrt hA))

theorem unitX_between {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    K.unitX p ∈ Ioo 0 1 := by
  have ht : p.2 ∈ Icc 0 K.height := ⟨hy.1.le,hy.2.le⟩
  have hw := K.width_positive ⟨hy.1.le,hy.2⟩
  unfold unitX
  rw [K.extendL_eq ht,K.extendedWidth_eq ht]
  exact ⟨div_pos (sub_pos.mpr hx.1) hw,(div_lt_one hw).2 (by dsimp [width]; linarith [hx.2])⟩

theorem left_scale_greater {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    ENNReal.ofReal (K.baseline p.2*K.unitX p) ≤
      volume (leftCap K.carrier (p.1/p.2) p.2) := by
  have hp : p.1/p.2*p.2=p.1 := div_mul_cancel₀ _ hy.1.ne'
  have h := K.left_cap_area_lower hy.1 hy.2.le (show p.1/p.2*p.2 ∈
    Icc (K.left p.2) (K.right p.2) from hp.symm ▸ ⟨hx.1.le,hx.2.le⟩)
  rw [hp] at h
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  have hu := K.unitX_between hy hx
  have hb := K.actual_equal_mass_bound ⟨hy.1.le,hy.2⟩
  have he : K.unitX p*K.width p.2 = p.1-K.left p.2 := by
    unfold unitX
    rw [K.extendL_eq ⟨hy.1.le,hy.2.le⟩,K.extendedWidth_eq ⟨hy.1.le,hy.2.le⟩]
    exact div_mul_cancel₀ _ (K.width_positive ⟨hy.1.le,hy.2⟩).ne'
  calc
    _ = K.unitX p * K.baseline p.2 := mul_comm _ _
    _ ≤ K.unitX p * (p.2*K.width p.2/2) := mul_le_mul_of_nonneg_left (by dsimp [baseline]; nlinarith) hu.1.le
    _ = p.2 * (K.unitX p*K.width p.2)/2 := by ring
    _ = _ := by rw [he]

theorem right_scale_greater {p : Plane} (hy : p.2 ∈ Ioo 0 K.height)
    (hx : p.1 ∈ Ioo (K.left p.2) (K.right p.2)) :
    ENNReal.ofReal (K.baseline p.2*(1-K.unitX p)) ≤
      volume (rightCap K.carrier (p.1/p.2) p.2) := by
  have hp : p.1/p.2*p.2=p.1 := div_mul_cancel₀ _ hy.1.ne'
  have h := K.right_cap_area_lower hy.1 hy.2.le (show p.1/p.2*p.2 ∈
    Icc (K.left p.2) (K.right p.2) from hp.symm ▸ ⟨hx.1.le,hx.2.le⟩)
  rw [hp] at h
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  have hu := K.unitX_between hy hx
  have hb := K.actual_equal_mass_bound ⟨hy.1.le,hy.2⟩
  have he : (1-K.unitX p)*K.width p.2 = K.right p.2-p.1 := by
    unfold unitX
    rw [K.extendL_eq ⟨hy.1.le,hy.2.le⟩,K.extendedWidth_eq ⟨hy.1.le,hy.2.le⟩,sub_mul,one_mul,
      div_mul_cancel₀ _ (K.width_positive ⟨hy.1.le,hy.2⟩).ne']
    unfold width
    ring
  calc
    _ = (1-K.unitX p) * K.baseline p.2 := mul_comm _ _
    _ ≤ (1-K.unitX p) * (p.2*K.width p.2/2) := mul_le_mul_of_nonneg_left
      (by dsimp [baseline]; nlinarith) (sub_nonneg.mpr hu.2.le)
    _ = p.2 * ((1-K.unitX p)*K.width p.2)/2 := by ring
    _ = _ := by rw [he]

end NormalBody
end SylvesterTriangle
