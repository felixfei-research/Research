import LiebActualWeakSlotMultiplierGraph

/-! Actual smooth nonnegative minimum of two signed approximate roots,
formed with the concrete smooth positive part. This avoids assuming
that smooth scalar approximants are nonnegative or ordered. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

def actualSmoothMinPair (κ r s : ℝ) :=
  actualSmoothPosPart κ r-actualSmoothPosPart κ (actualSmoothPosPart κ r-actualSmoothPosPart κ s)
def actualSmoothMinRJet (κ r s : ℝ) :=
  (1-actualSmoothPosPartJet κ (actualSmoothPosPart κ r-actualSmoothPosPart κ s))*actualSmoothPosPartJet κ r
def actualSmoothMinSJet (κ r s : ℝ) :=
  actualSmoothPosPartJet κ (actualSmoothPosPart κ r-actualSmoothPosPart κ s)*actualSmoothPosPartJet κ s

theorem actual_smooth_min_pair_bounds (κ r s : ℝ) (hκ : 0<κ) :
    0≤actualSmoothMinPair κ r s ∧ actualSmoothMinPair κ r s≤actualSmoothPosPart κ r := by
  have hR := actual_smooth_pos_part_bounds κ r hκ
  have hS := actual_smooth_pos_part_bounds κ s hκ
  have h := actual_smooth_pos_part_bounds κ (actualSmoothPosPart κ r-actualSmoothPosPart κ s) hκ
  unfold actualSmoothMinPair
  exact ⟨sub_nonneg.mpr (h.2.trans (max_le (sub_le_self _ hS.1) hR.1)),sub_le_self _ h.1⟩

theorem actual_smooth_min_pair_derivative (κ : ℝ) (hκ : 0<κ)
    (r s : ℝ→ℝ) (x dr ds : ℝ) (hr : HasDerivAt r dr x) (hs : HasDerivAt s ds x) :
    HasDerivAt (fun x=>actualSmoothMinPair κ (r x) (s x))
      (actualSmoothMinRJet κ (r x) (s x)*dr+actualSmoothMinSJet κ (r x) (s x)*ds) x := by
  have hR := (actual_smooth_pos_part_derivative κ (r x) hκ).comp x hr
  have hS := (actual_smooth_pos_part_derivative κ (s x) hκ).comp x hs
  have h := hR.sub ((actual_smooth_pos_part_derivative κ (actualSmoothPosPart κ (r x)-actualSmoothPosPart κ (s x)) hκ).comp x (hR.sub hS))
  convert h using 1
  simp only [actualSmoothMinRJet,actualSmoothMinSJet,Function.comp_apply]
  ring

theorem actual_smooth_min_pair_jet_bound :
    ∃ C : ℝ,1≤C ∧ ∀ κ r s,0<κ→|actualSmoothMinRJet κ r s|≤C ∧ |actualSmoothMinSJet κ r s|≤C := by
  obtain ⟨M,hM,hJ⟩ := actual_smooth_pos_part_jet_bound
  have hMn : 0≤M := zero_le_one.trans hM
  refine ⟨(1+M)*M,by nlinarith only [mul_nonneg (sub_nonneg.mpr hM) hMn,hM],?_⟩
  intro κ r s hκ
  unfold actualSmoothMinRJet actualSmoothMinSJet
  rw [abs_mul,abs_mul]
  have hA : |1-actualSmoothPosPartJet κ (actualSmoothPosPart κ r-actualSmoothPosPart κ s)|≤1+M := by
    have h := abs_sub_le (1:ℝ) 0 (actualSmoothPosPartJet κ (actualSmoothPosPart κ r-actualSmoothPosPart κ s))
    simp only [sub_zero,abs_one,zero_sub,abs_neg] at h
    exact h.trans (add_le_add_left (hJ κ _ hκ) 1)
  refine ⟨mul_le_mul hA (hJ κ r hκ) (abs_nonneg _) (by positivity),?_⟩
  · exact (mul_le_mul (hJ κ _ hκ) (hJ κ s hκ) (abs_nonneg _) hMn).trans (mul_le_mul_of_nonneg_right (by linarith) hMn)

theorem actual_smooth_min_pair_continuous (κ : ℝ) (hκ : 0<κ) :
    Continuous (fun p : ℝ×ℝ=>actualSmoothMinPair κ p.1 p.2) ∧
    Continuous (fun p : ℝ×ℝ=>actualSmoothMinRJet κ p.1 p.2) ∧
    Continuous (fun p : ℝ×ℝ=>actualSmoothMinSJet κ p.1 p.2) := by
  have hC : Continuous (actualSmoothPosPart κ) := (fun x=>actual_smooth_pos_part_derivative κ x hκ |>.continuousAt) |> continuous_iff_continuousAt.mpr
  have hJ := actual_smooth_pos_part_jet_continuous κ
  let D (p:ℝ×ℝ) := actualSmoothPosPart κ p.1-actualSmoothPosPart κ p.2
  have hD : Continuous D := (hC.comp continuous_fst).sub (hC.comp continuous_snd)
  exact ⟨(hC.comp continuous_fst).sub (hC.comp hD),
    (continuous_const.sub (hJ.comp hD)).mul (hJ.comp continuous_fst),
    (hJ.comp hD).mul (hJ.comp continuous_snd)⟩

theorem actual_smooth_min_pair_error (κ r s : ℝ) (hκ : 0<κ) (hr : 0≤r) (hs : 0≤s) :
    |actualSmoothMinPair κ r s-min r s|≤3*κ := by
  have hP (t : ℝ) : |actualSmoothPosPart κ t-max t 0|≤κ := by
    by_cases h : t≤0
    · simp [(actual_smooth_pos_part_zero κ t hκ h).1,max_eq_right h,hκ.le]
    · by_cases h' : κ<t
      · rw [(actual_smooth_pos_part_positive_exact κ t hκ h').1,max_eq_left (le_of_not_ge h),sub_self,abs_zero]
        exact hκ.le
      · have hB := actual_smooth_pos_part_bounds κ t hκ
        rw [max_eq_left (le_of_not_ge h),abs_of_nonpos (by rw [max_eq_left (le_of_not_ge h)] at hB; exact sub_nonpos.mpr hB.2)]
        linarith only [hB.1,le_of_not_gt h']
  let A := actualSmoothPosPart κ r
  let B := actualSmoothPosPart κ s
  have h1 : |A-r|≤κ := by simpa only [A,max_eq_left hr] using hP r
  have h2 : |B-s|≤κ := by simpa only [B,max_eq_left hs] using hP s
  have h3 : |A-actualSmoothPosPart κ (A-B)-min A B|≤κ := by
    have h := hP (A-B)
    have he : A-max (A-B) 0=min A B := by
      rcases le_or_gt A B with h|h
      · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h,sub_zero]
      · rw [max_eq_left (sub_nonneg.mpr h.le),min_eq_right h.le]
        ring
    rw [←he]
    have hEq : A-actualSmoothPosPart κ (A-B)-(A-max (A-B) 0)= -(actualSmoothPosPart κ (A-B)-max (A-B) 0) := by ring
    rw [hEq,abs_neg]
    exact h
  have h4 : |min A B-min r s|≤2*κ := by
    rw [abs_le] at h1 h2 ⊢
    constructor
    · have hR : min r s-κ≤A := by linarith only [h1.1,min_le_left r s]
      have hS : min r s-κ≤B := by linarith only [h2.1,min_le_right r s]
      linarith only [le_min hR hS,hκ.le]
    · rcases le_or_gt r s with h|h
      · rw [min_eq_left h]
        linarith only [h1.2,min_le_left A B,hκ.le]
      · rw [min_eq_right h.le]
        linarith only [h2.2,min_le_right A B,hκ.le]
  unfold actualSmoothMinPair
  change |A-actualSmoothPosPart κ (A-B)-min r s|≤_
  rw [show A-actualSmoothPosPart κ (A-B)-min r s=(A-actualSmoothPosPart κ (A-B)-min A B)+(min A B-min r s) by ring]
  exact (abs_add_le ..).trans (by linarith only [h3,h4])

#print axioms actual_smooth_min_pair_bounds
#print axioms actual_smooth_min_pair_derivative
#print axioms actual_smooth_min_pair_jet_bound
#print axioms actual_smooth_min_pair_continuous
#print axioms actual_smooth_min_pair_error
end LiebFiniteSpinSewing
