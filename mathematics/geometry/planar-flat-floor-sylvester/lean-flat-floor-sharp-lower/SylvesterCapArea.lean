import SylvesterSliceArea

open Set MeasureTheory intervalIntegral
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle
namespace NormalBody
variable (K : NormalBody)

theorem floor_left : K.left 0 = 0 := by
  have hZ : K.slice 0 = Icc 0 1 := by ext x; exact K.floor x
  have he := (K.endpoints ⟨le_rfl,K.height_pos.le⟩).2.2
  rw [hZ] at he
  have h₁ : K.left 0 ≤ 0 := (he ▸ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).1
  have hl := (K.endpoints ⟨le_rfl,K.height_pos.le⟩).1
  rw [hZ] at hl
  exact le_antisymm h₁ hl.1

theorem floor_right : K.right 0 = 1 := by
  have hZ : K.slice 0 = Icc 0 1 := by ext x; exact K.floor x
  have he := (K.endpoints ⟨le_rfl,K.height_pos.le⟩).2.2
  rw [hZ] at he
  have h₁ : 1 ≤ K.right 0 := (he ▸ (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).2
  have hr := (K.endpoints ⟨le_rfl,K.height_pos.le⟩).2.1
  rw [hZ] at hr
  exact le_antisymm hr.2 h₁

theorem slice_chords {z y : ℝ} (hz : 0 < z) (hzH : z ≤ K.height)
    (hy : y ∈ Icc 0 z) :
    K.left y ≤ (y/z)*K.left z ∧ 1+(y/z)*(K.right z-1) ≤ K.right y := by
  let v := y/z
  have hv : v ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hy.1 hz.le,(div_le_one hz).2 hy.2⟩
  have he : (1-v)*0+v*z = y := by rw [mul_zero,zero_add]; exact div_mul_cancel₀ y hz.ne'
  have h := K.chord_endpoints ⟨le_rfl,K.height_pos.le⟩ ⟨hz.le,hzH⟩
    (sub_nonneg.mpr hv.2) hv.1 (show 1-v+v=1 by ring)
  rw [he,K.floor_left,K.floor_right] at h
  exact ⟨by simpa using h.1,by nlinarith [h.2]⟩

def leftWedge (a z : ℝ) : Set Plane :=
  {p | p.2 ∈ Ioo 0 z ∧ p.1 ∈ Ico ((p.2/z)*K.left z) (a*p.2)}
def rightWedge (a z : ℝ) : Set Plane :=
  {p | p.2 ∈ Ioo 0 z ∧ p.1 ∈ Ioc (1+(a-1/z)*p.2) (1+(p.2/z)*(K.right z-1))}

theorem leftWedge_subset {a z : ℝ} (hz : 0 < z) (hzH : z ≤ K.height)
    (hP : a*z ≤ K.right z) : K.leftWedge a z ⊆ leftCap K.carrier a z := by
  intro p h
  have h₁ := K.slice_chords hz hzH ⟨h.1.1.le,h.1.2.le⟩
  have hC : p.1 ∈ K.slice p.2 := by
    rw [(K.endpoints ⟨h.1.1.le,h.1.2.le.trans hzH⟩).2.2]
    refine ⟨h₁.1.trans h.2.1,?_⟩
    have he : a*p.2 = (p.2/z)*(a*z) := by field_simp <;> ring
    have hle := mul_le_mul_of_nonneg_left hP (div_nonneg h.1.1.le hz.le)
    have hb : (p.2/z) ≤ 1 := (div_le_one hz).2 h.1.2.le
    exact h.2.2.le.trans (he ▸ hle.trans (by linarith [h₁.2]))
  exact ⟨⟨hC,h.1.1,h.1.2⟩,h.2.2⟩

theorem rightWedge_subset {a z : ℝ} (hz : 0 < z) (hzH : z ≤ K.height)
    (hP : K.left z ≤ a*z) : K.rightWedge a z ⊆ rightCap K.carrier a z := by
  intro p h
  have h₁ := K.slice_chords hz hzH ⟨h.1.1.le,h.1.2.le⟩
  have hC : p.1 ∈ K.slice p.2 := by
    rw [(K.endpoints ⟨h.1.1.le,h.1.2.le.trans hzH⟩).2.2]
    refine ⟨?_,h.2.2.trans h₁.2⟩
    have hle := mul_le_mul_of_nonneg_left hP (div_nonneg h.1.1.le hz.le)
    have hb : (p.2/z) ≤ 1 := (div_le_one hz).2 h.1.2.le
    have he : (p.2/z)*(a*z) = a*p.2 := by field_simp <;> ring
    have hd : (1/z)*p.2 = p.2/z := by ring
    rw [he] at hle
    exact h₁.1.trans (hle.trans (le_trans (by linarith : a*p.2 ≤ 1+(a-1/z)*p.2) h.2.1.le))
  exact ⟨⟨hC,h.1.1,h.1.2⟩,h.2.1⟩

theorem leftWedge_volume {a z : ℝ} (hz : 0 < z) (hP : K.left z ≤ a*z) :
    volume (K.leftWedge a z) = ENNReal.ofReal (z*(a*z-K.left z)/2) := by
  have hleft : Continuous fun p : Plane => p.2/z*K.left z :=
    (continuous_snd.div_const z).mul continuous_const
  have hright : Continuous fun p : Plane => a*p.2 := continuous_const.mul continuous_snd
  have hm : MeasurableSet (K.leftWedge a z) :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      ((isClosed_le hleft continuous_fst).measurableSet.inter (isOpen_lt continuous_fst hright).measurableSet)
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm hm]
  have hsec (t : ℝ) : volume ((fun x : ℝ => (x,t)) ⁻¹' K.leftWedge a z) =
      (Ioo 0 z).indicator (fun t => ENNReal.ofReal (t*(a-K.left z/z))) t := by
    by_cases ht : t ∈ Ioo 0 z
    · rw [indicator_of_mem ht,show (fun x : ℝ => (x,t)) ⁻¹' K.leftWedge a z =
        Ico (t/z*K.left z) (a*t) by ext x; change (t ∈ Ioo 0 z ∧ _) ↔ _; simp only [ht,true_and],
        Real.volume_Ico]
      congr 1
      ring
    · rw [indicator_of_notMem ht,show (fun x : ℝ => (x,t)) ⁻¹' K.leftWedge a z =
        ∅ by ext x; change (t ∈ Ioo 0 z ∧ _) ↔ False; simp only [ht,false_and],measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntervalIntegrable (fun t : ℝ => t*(a-K.left z/z)) volume 0 z :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1]
  · congr 1
    rw [← intervalIntegral.integral_of_le hz.le,intervalIntegral.integral_mul_const,integral_id,zero_pow (by decide),sub_zero]
    field_simp <;> ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg ht.1.le (sub_nonneg.mpr ((div_le_iff₀ hz).mpr hP))

theorem left_cap_area_lower {a z : ℝ} (hz : 0 < z) (hzH : z ≤ K.height)
    (hP : a*z ∈ Icc (K.left z) (K.right z)) :
    ENNReal.ofReal (z*(a*z-K.left z)/2) ≤ volume (leftCap K.carrier a z) :=
  K.leftWedge_volume hz hP.1 ▸ measure_mono (K.leftWedge_subset hz hzH hP.2)

theorem rightWedge_volume {a z : ℝ} (hz : 0 < z) (hP : a*z ≤ K.right z) :
    volume (K.rightWedge a z) = ENNReal.ofReal (z*(K.right z-a*z)/2) := by
  have hleft : Continuous fun p : Plane => 1+(a-1/z)*p.2 :=
    continuous_const.add (continuous_const.mul continuous_snd)
  have hright : Continuous fun p : Plane => 1+(p.2/z)*(K.right z-1) := continuous_const.add ((continuous_snd.div_const z).mul continuous_const)
  have hm : MeasurableSet (K.rightWedge a z) :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      ((isOpen_lt hleft continuous_fst).measurableSet.inter (isClosed_le continuous_fst hright).measurableSet)
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm hm]
  have hsec (t : ℝ) : volume ((fun x : ℝ => (x,t)) ⁻¹' K.rightWedge a z) =
      (Ioo 0 z).indicator (fun t => ENNReal.ofReal (t*(K.right z/z-a))) t := by
    by_cases ht : t ∈ Ioo 0 z
    · rw [indicator_of_mem ht,show (fun x : ℝ => (x,t)) ⁻¹' K.rightWedge a z =
        Ioc (1+(a-1/z)*t) (1+(t/z)*(K.right z-1)) by ext x; change (t ∈ Ioo 0 z ∧ _) ↔ _; simp only [ht,true_and],
        Real.volume_Ioc]
      congr 1
      ring
    · rw [indicator_of_notMem ht,show (fun x : ℝ => (x,t)) ⁻¹' K.rightWedge a z =
        ∅ by ext x; change (t ∈ Ioo 0 z ∧ _) ↔ False; simp only [ht,false_and],measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntervalIntegrable (fun t : ℝ => t*(K.right z/z-a)) volume 0 z :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1]
  · congr 1
    rw [← intervalIntegral.integral_of_le hz.le,intervalIntegral.integral_mul_const,integral_id,zero_pow (by decide),sub_zero]
    field_simp <;> ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg ht.1.le (sub_nonneg.mpr ((le_div_iff₀ hz).mpr hP))

theorem right_cap_area_lower {a z : ℝ} (hz : 0 < z) (hzH : z ≤ K.height)
    (hP : a*z ∈ Icc (K.left z) (K.right z)) :
    ENNReal.ofReal (z*(K.right z-a*z)/2) ≤ volume (rightCap K.carrier a z) :=
  K.rightWedge_volume hz hP.2 ▸ measure_mono (K.rightWedge_subset hz hzH hP.1)

end NormalBody
end SylvesterTriangle
