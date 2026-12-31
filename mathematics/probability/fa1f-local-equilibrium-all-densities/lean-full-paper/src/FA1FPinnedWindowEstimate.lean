import FA1FWindowMartingaleIdentity
noncomputable section
open scoped BigOperators
namespace FA1FLine

def goodWindowEnergy {k : ℕ} (q : ℝ) (ℓ j : ℕ) (f : (Fin k→Bool)→ℝ) : ℝ :=
  if hj : j<k then prodNormSq (spinWeight q)
    ((fun x=>1-windowBad k j ℓ x)*(f-coordAvg (spinWeight q) ⟨j,hj⟩ f)) else 0

theorem goodWindowEnergy_nonneg {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (ℓ j : ℕ) (f : (Fin k→Bool)→ℝ) : 0≤goodWindowEnergy q ℓ j f := by
  unfold goodWindowEnergy;split
  · exact prodNormSq_nonneg _ (spinWeight_nonneg hq hQ) _
  · norm_num

theorem windowBadRate_bounds {q : ℝ} (hq : 0≤q) (hQ : q≤1) (k j ℓ : ℕ) :
    0≤windowBadRate q k j ℓ ∧ windowBadRate q k j ℓ≤(1-q)^ℓ := by
  have H : 0≤(1-q)^ℓ := pow_nonneg (sub_nonneg.mpr hQ) _
  unfold windowBadRate;split
  · exact ⟨H,le_rfl⟩
  · exact ⟨le_rfl,H⟩

theorem pinned_window_estimate {k j : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (ℓ : ℕ) (hj : j<k) (f : (Fin k→Bool)→ℝ) :
    (1-(1-q)^ℓ)^2*prodNormSq (spinWeight q) (prefixDiff (spinWeight q) f j) ≤
      2*goodWindowEnergy q ℓ j f+2*(1-q)^ℓ*
        ∑ a∈Finset.Ico (j+1) (windowEnd k j ℓ),prodNormSq (spinWeight q) (prefixDiff (spinWeight q) f a) := by
  let π := spinWeight q
  let s := tailSites k (j+1)
  let m := windowEnd k j ℓ
  let i : Fin k := ⟨j,hj⟩
  let b := windowBad k j ℓ
  let r := windowBadRate q k j ℓ
  let R := (1-q)^ℓ
  let d := prefixDiff π f j
  let u := f-coordAvg π i f
  let W := prefixAvg π f m-prefixAvg π f (j+1)
  let Z := W-coordAvg π i W
  let A := avgOn π s ((fun x=>1-b x)*u)
  let B := avgOn π s (b*Z)
  have hπ := spinWeight_nonneg hq hQ
  have Hπ := spinWeight_normalized q
  have E : (1-r)•d=A+B := window_martingale_identity hj f
  have H := prodNormSq_add_bound π hπ A B
  rw [←E,prodNormSq_smul] at H
  have HA : prodNormSq π A≤goodWindowEnergy q ℓ j f := by
    unfold goodWindowEnergy
    rw [dif_pos hj]
    exact avgOn_normSq_contract π hπ Hπ s _
  have hr := windowBadRate_bounds hq hQ k j ℓ
  have HB : prodNormSq π B≤r*prodNormSq π Z := by
    exact avgOn_mask_contract π hπ Hπ s b Z (windowBad_indicator k j ℓ) r hr.1
      (windowBad_actual_average k j ℓ hj)
  have HC := coordDifference_contract π hπ Hπ i W
  have HW : prodNormSq π W = ∑ a∈Finset.Ico (j+1) m,prodNormSq π (prefixDiff π f a) :=
    prefixDiff_window_norm π Hπ f (windowEnd_bounds (ℓ:=ℓ) hj).1 (windowEnd_bounds (ℓ:=ℓ) hj).2
  have R0 : 0≤R := pow_nonneg (sub_nonneg.mpr hQ) _
  have R1 : R≤1 := pow_le_one₀ (sub_nonneg.mpr hQ) (by linarith)
  have hsq : (1-R)^2≤(1-r)^2 := by
    have K : 1-R≤1-r := by linarith only [hr.2]
    exact pow_le_pow_left₀ (sub_nonneg.mpr R1) K 2
  have Hn := prodNormSq_nonneg π hπ d
  have Wn := prodNormSq_nonneg π hπ W
  have HBR : prodNormSq π B≤R*prodNormSq π W :=
    HB.trans ((mul_le_mul_of_nonneg_left HC hr.1).trans (mul_le_mul_of_nonneg_right hr.2 Wn))
  change (1-R)^2*prodNormSq π d≤2*goodWindowEnergy q ℓ j f+
      2*R*(∑ a∈Finset.Ico (j+1) m,prodNormSq π (prefixDiff π f a))
  rw [←HW]
  exact (mul_le_mul_of_nonneg_right hsq Hn).trans (H.trans (by linarith only [HA,HBR]))

#print axioms pinned_window_estimate
end FA1FLine
