import SemidiskLipschitzFTC
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped NNReal Topology

def radialRamp (a b r : ℝ) := min 1 (max 0 ((r-a)/(b-a)))
def radialTrap (a b c d r : ℝ) := radialRamp a b r - radialRamp c d r
def stepDerivative (a b c d : ℝ) (r : ℝ) :=
  (Ioo a b).indicator (fun _ => (b-a)⁻¹) r -
    (Ioo c d).indicator (fun _ => (d-c)⁻¹) r

theorem radialRamp_at_left {a b r : ℝ} (hab : a<b) (hr : r≤a) : radialRamp a b r=0 := by
  unfold radialRamp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) (sub_nonneg.2 hab.le))]
  norm_num

theorem radialRamp_at_right {a b r : ℝ} (hab : a<b) (hr : b≤r) : radialRamp a b r=1 := by
  unfold radialRamp
  apply min_eq_left
  exact le_trans ((le_div_iff₀ (sub_pos.2 hab)).2 (by linarith)) (le_max_right _ _)

theorem radialRamp_middle {a b r : ℝ} (hab : a<b) (hr : r∈Icc a b) :
    radialRamp a b r=(r-a)/(b-a) := by
  unfold radialRamp
  rw [max_eq_right (div_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hab.le))]
  exact min_eq_right ((div_le_iff₀ (sub_pos.2 hab)).2 (by linarith [hr.2]))

theorem ramp_bound (a b r : ℝ) : radialRamp a b r∈Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem radialTrap_nonneg {a b c d : ℝ} (hab : a<b) (hbc : b≤c) (hcd : c<d) (r : ℝ) :
    0≤radialTrap a b c d r := by
  unfold radialTrap
  by_cases h : r≤c
  · rw [radialRamp_at_left hcd h,sub_zero]
    exact (ramp_bound ..).1
  · rw [radialRamp_at_right hab (hbc.trans (le_of_not_ge h))]
    exact sub_nonneg.2 (ramp_bound ..).2

theorem radialTrap_compact {a b c d : ℝ} (hab : a<b) (hbc : b≤c) (hcd : c<d) :
    tsupport (radialTrap a b c d) ⊆ Icc a d := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  apply not_not.mp
  intro h
  apply hr
  rcases not_and_or.1 h with ha|hd
  · unfold radialTrap
    rw [radialRamp_at_left hab (le_of_not_ge ha)]
    rw [radialRamp_at_left hcd ((le_of_not_ge ha).trans (hab.le.trans hbc)),sub_zero]
  · unfold radialTrap
    rw [radialRamp_at_right hab (hbc.trans (hcd.le.trans (le_of_not_ge hd))),
      radialRamp_at_right hcd (le_of_not_ge hd),sub_self]

theorem radialRamp_hasDeriv {a b r : ℝ} (hab : a<b) (ha : r≠a) (hb : r≠b) :
    HasDerivAt (radialRamp a b) ((Ioo a b).indicator (fun _ => (b-a)⁻¹) r) r := by
  by_cases ham : r<a
  · rw [indicator_of_notMem (fun h=>not_lt_of_ge ham.le h.1)]
    apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ham] with x hx
    exact radialRamp_at_left hab hx.le
  · by_cases hbr : b<r
    · rw [indicator_of_notMem (fun h=>not_lt_of_ge hbr.le h.2)]
      apply (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hbr] with x hx
      exact radialRamp_at_right hab hx.le
    · have hi : r∈Ioo a b := ⟨lt_of_le_of_ne (le_of_not_gt ham) ha.symm,lt_of_le_of_ne (le_of_not_gt hbr) hb⟩
      rw [indicator_of_mem hi]
      have H : HasDerivAt (fun x : ℝ => (x-a)/(b-a)) (b-a)⁻¹ r := by
        simpa only [one_div] using ((hasDerivAt_id r).sub_const a).div_const (b-a)
      apply H.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hi.1 hi.2] with x hx
      exact radialRamp_middle hab ⟨hx.1.le,hx.2.le⟩

theorem radialTrap_hasDeriv {a b c d r : ℝ} (hab : a<b) (hcd : c<d)
    (ha:r≠a) (hb:r≠b) (hc:r≠c) (hd:r≠d) :
    HasDerivAt (radialTrap a b c d) (stepDerivative a b c d r) r :=
  (radialRamp_hasDeriv hab ha hb).sub (radialRamp_hasDeriv hcd hc hd)

theorem radialRamp_lip (a b : ℝ) :
    LipschitzWith ⟨‖(b-a)⁻¹‖,norm_nonneg _⟩ (radialRamp a b) := by
  have h : LipschitzWith ⟨‖(b-a)⁻¹‖,norm_nonneg _⟩ (fun x : ℝ => (x-a)/(b-a)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [Real.dist_eq,Real.norm_eq_abs,div_eq_mul_inv,← sub_mul,abs_mul]
    rw [show x-a-(y-a)=x-y by ring]; exact le_of_eq (mul_comm ..)
  unfold radialRamp
  exact (h.const_max 0).const_min 1

theorem radialTrap_lip (a b c d : ℝ) :
    ∃ C : ℝ≥0,LipschitzWith C (radialTrap a b c d) :=
  ⟨_,(radialRamp_lip a b).sub (radialRamp_lip c d)⟩

#print axioms radialTrap_hasDeriv
end SemidiskModel
