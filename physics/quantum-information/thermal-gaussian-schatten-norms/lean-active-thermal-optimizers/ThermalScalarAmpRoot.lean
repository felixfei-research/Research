import ThermalScalarMean

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def ampBase (k r : ℝ) := 1-(1-r)/k
def dualExp (p : ℝ) := 1+(p-1)⁻¹
def ampDrive (k p q r : ℝ) :=
  let R := (ampBase k r)^(q-1)
  R-(k-(k-1)*R)*r^(p-1)

theorem ampBase_mem {k r : ℝ} (hk : 1<k) (hr : r∈Ico 0 1) :
    ampBase k r∈Ioo 0 1 := by
  have hk0 : 0<k := by linarith
  unfold ampBase
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hk0).2 (by linarith [hr.1])),
    sub_lt_self _ (div_pos (sub_pos.mpr hr.2) hk0)⟩

theorem ampBase_strict {k : ℝ} (hk : 0<k) : StrictMono (ampBase k) := by
  intro x y h
  unfold ampBase
  exact sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_left h 1) hk) 1

theorem dualExp_order {p q : ℝ} (hp : 1<p) (hpq : p<q) :
    1<dualExp q ∧ dualExp q<dualExp p := by
  exact ⟨lt_add_of_pos_right _ (inv_pos.mpr (by linarith)),
    add_lt_add_left ((inv_lt_inv₀ (by linarith : 0<q-1) (by linarith : 0<p-1)).2 (by linarith)) 1⟩

theorem rpow_undo {r t : ℝ} (hr : 0≤r) (ht : 0<t) : (r^t)^(t⁻¹)=r := by
  rw [← Real.rpow_mul hr,mul_inv_cancel₀ ht.ne',Real.rpow_one]

theorem rpow_redo {r t : ℝ} (hr : 0≤r) (ht : 0<t) : (r^(t⁻¹))^t=r := by
  rw [← Real.rpow_mul hr,inv_mul_cancel₀ ht.ne',Real.rpow_one]

theorem lossBase_inv_eq {k R : ℝ} (hk : 1<k) (hR : R∈Icc 0 1) :
    0<k-(k-1)*R ∧ lossBase k⁻¹ R=R/(k-(k-1)*R) := by
  have hk0 : 0<k := by linarith
  have hD : 0<k-(k-1)*R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hR.2)]
  have hDL := (lossDenom_pos (inv_pos.mpr hk0) (inv_le_one_of_one_le₀ hk.le) hR.2).ne'
  refine ⟨hD,?_⟩
  unfold lossBase
  have hden : lossDenom k⁻¹ R=(k-(k-1)*R)/k := by
    unfold lossDenom
    field_simp [hk0.ne'] <;> ring
  rw [hden]
  field_simp [hk0.ne',hD.ne']

theorem ampDrive_sign {k p q r : ℝ} (hk : 1<k) (hp : 1<p) (hq : 1<q)
    (hr : r∈Ico 0 1) :
    let R := (ampBase k r)^(q-1)
    let D := lossDiff k⁻¹ (dualExp q) (dualExp p) R
    (0<ampDrive k p q r ↔ 0<D) ∧
    (ampDrive k p q r<0 ↔ D<0) ∧
    (ampDrive k p q r=0 ↔ D=0) := by
  let s := ampBase k r
  let R := s^(q-1)
  let S := r^(p-1)
  let T := lossBase k⁻¹ R
  have hk0 : 0<k := by linarith
  have hp1 : 0<p-1 := by linarith
  have hq1 : 0<q-1 := by linarith
  have hs : s∈Ioo (0:ℝ) 1 := ampBase_mem hk hr
  have hR : R∈Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hs.1 _,by
    simpa [R] using Real.rpow_lt_rpow hs.1.le hs.2 hq1⟩
  have hS : 0≤S := Real.rpow_nonneg hr.1 _
  obtain ⟨hK,hT⟩ := lossBase_inv_eq hk ⟨hR.1.le,hR.2.le⟩
  have hT0 : 0≤T := by
    change 0≤lossBase k⁻¹ R
    rw [hT]
    exact div_nonneg hR.1.le hK.le
  have hA : ampDrive k p q r=(k-(k-1)*R)*(T-S) := by
    change R-(k-(k-1)*R)*S=(k-(k-1)*R)*(lossBase k⁻¹ R-S)
    rw [hT,mul_sub,mul_div_cancel₀ _ hK.ne']
  have hD : lossDiff k⁻¹ (dualExp q) (dualExp p) R =
      k⁻¹*(T^((p-1)⁻¹)-S^((p-1)⁻¹)) := by
    have e₁ : dualExp p-1=(p-1)⁻¹ := by unfold dualExp; ring
    have e₂ : dualExp q-1=(q-1)⁻¹ := by unfold dualExp; ring
    unfold lossDiff
    rw [e₁,e₂]
    change 1-k⁻¹+k⁻¹*T^((p-1)⁻¹)-R^((q-1)⁻¹) = _
    rw [show R^((q-1)⁻¹)=s from rpow_undo hs.1.le hq1,
      show S^((p-1)⁻¹)=r from rpow_undo hr.1 hp1]
    unfold s ampBase
    ring
  dsimp only
  change (_ ↔ 0<lossDiff k⁻¹ _ _ R) ∧ (_ ↔ lossDiff k⁻¹ _ _ R<0) ∧
    (_ ↔ lossDiff k⁻¹ _ _ R=0)
  rw [hA,hD]
  have h1 := inv_pos.mpr hp1
  have h2 := inv_pos.mpr hk0
  constructor
  · rw [mul_pos_iff_of_pos_left hK,mul_pos_iff_of_pos_left h2,sub_pos,sub_pos]
    exact (Real.rpow_lt_rpow_iff hS hT0 h1).symm
  constructor
  · have hLeft : (k-(k-1)*R)*(T-S)<0 ↔ T-S<0 := by
      simpa only [mul_zero] using (mul_lt_mul_left hK (b:=T-S) (c:=0))
    have hRight : k⁻¹*(T^((p-1)⁻¹)-S^((p-1)⁻¹))<0 ↔ T^((p-1)⁻¹)-S^((p-1)⁻¹)<0 := by
      simpa only [mul_zero] using (mul_lt_mul_left h2 (b:=T^((p-1)⁻¹)-S^((p-1)⁻¹)) (c:=0))
    rw [hLeft,hRight,sub_neg,sub_neg]
    exact (Real.rpow_lt_rpow_iff hT0 hS h1).symm
  · rw [mul_eq_zero,mul_eq_zero,or_iff_right hK.ne',or_iff_right h2.ne',sub_eq_zero,sub_eq_zero]
    constructor
    · intro H; rw [H]
    · intro H
      by_contra HN
      rcases lt_or_gt_of_ne HN with HN|HN
      · exact (Real.rpow_lt_rpow hT0 HN h1).ne H
      · exact (Real.rpow_lt_rpow hS HN h1).ne' H

theorem ampDrive_single_crossing {k p q : ℝ} (hk : 1<k) (hp : 1<p) (hpq : p<q) :
    ∃ r∈Ioo (0:ℝ) 1, ampDrive k p q r=0 ∧
      (∀ x∈Ico 0 r, 0<ampDrive k p q x) ∧
      (∀ x∈Ioo r 1, ampDrive k p q x<0) := by
  have hk0 : 0<k := by linarith
  have hp1 : 0<p-1 := by linarith
  have hq1 : 0<q-1 := by linarith
  have hki := inv_pos.mpr hk0
  have hKi : k⁻¹<1 := inv_lt_one_of_one_lt₀ hk
  obtain ⟨hq',hqp'⟩ := dualExp_order hp hpq
  obtain ⟨R,hR,hRzero,hRL,hRU⟩ := lossDiff_single_crossing hki hKi hq' hqp'
  let s₀ := ampBase k 0
  let R₀ := s₀^(q-1)
  have hs0 : s₀∈Ioo (0:ℝ) 1 := ampBase_mem hk ⟨le_rfl,by norm_num⟩
  have hR0 : R₀∈Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hs0.1 _,by
    simpa [R₀] using Real.rpow_lt_rpow hs0.1.le hs0.2 hq1⟩
  have hR0p : 0<lossDiff k⁻¹ (dualExp q) (dualExp p) R₀ :=
    (ampDrive_sign hk hp (hp.trans hpq) (r:=0) ⟨le_rfl,by norm_num⟩).1.mp (by
      simpa [ampDrive,R₀,s₀,Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using hR0.1)
  have hRlt : R₀<R := by
    by_contra H
    have hl : R≤R₀ := le_of_not_gt H
    rcases hl.eq_or_lt with h|h
    · rw [h] at hRzero
      exact hR0p.ne' hRzero
    · exact (not_lt_of_ge hR0p.le) (hRU R₀ ⟨h,hR0.2⟩)
  let s := R^((q-1)⁻¹)
  let r := 1-k*(1-s)
  have hss₀ : s₀<s := by
    have h := Real.rpow_lt_rpow hR0.1.le hRlt (inv_pos.mpr hq1)
    change R₀^((q-1)⁻¹)<s at h
    rwa [show R₀^((q-1)⁻¹)=s₀ from rpow_undo hs0.1.le hq1] at h
  have hs1 : s<1 := by simpa [s] using Real.rpow_lt_rpow hR.1.le hR.2 (inv_pos.mpr hq1)
  have hr0 : 0<r := by
    have hs₀eq : k*(1-s₀)=1 := by unfold s₀ ampBase; field_simp [hk0.ne']; ring
    have h := mul_lt_mul_of_pos_left (sub_lt_sub_left hss₀ 1) hk0
    rw [hs₀eq] at h
    exact sub_pos.mpr h
  have hr1 : r<1 := sub_lt_self _ (mul_pos hk0 (sub_pos.mpr hs1))
  have hs_eq : ampBase k r=s := by unfold ampBase r; field_simp [hk0.ne']; ring
  have hR_eq : (ampBase k r)^(q-1)=R := by rw [hs_eq]; exact rpow_redo hR.1.le hq1
  have hAmpZero := (ampDrive_sign hk hp (hp.trans hpq) (r:=r) ⟨hr0.le,hr1⟩).2.2
  rw [hR_eq] at hAmpZero
  refine ⟨r,⟨hr0,hr1⟩,hAmpZero.mpr hRzero,?_,?_⟩
  · intro x hx
    have hX : x∈Ico (0:ℝ) 1 := ⟨hx.1,hx.2.trans hr1⟩
    apply (ampDrive_sign hk hp (hp.trans hpq) hX).1.mpr
    apply hRL
    refine ⟨Real.rpow_nonneg (ampBase_mem hk hX).1.le _,?_⟩
    rw [← hR_eq]
    exact Real.rpow_lt_rpow (ampBase_mem hk hX).1.le (ampBase_strict hk0 hx.2) hq1
  · intro x hx
    have hX : x∈Ico (0:ℝ) 1 := ⟨hr0.le.trans hx.1.le,hx.2⟩
    apply (ampDrive_sign hk hp (hp.trans hpq) hX).2.1.mpr
    apply hRU
    refine ⟨?_,?_⟩
    · rw [← hR_eq]
      exact Real.rpow_lt_rpow (ampBase_mem hk ⟨hr0.le,hr1⟩).1.le (ampBase_strict hk0 hx.1) hq1
    · simpa using Real.rpow_lt_rpow (ampBase_mem hk hX).1.le (ampBase_mem hk hX).2 hq1

#print axioms ampDrive_single_crossing
end
end ThermalScalar
