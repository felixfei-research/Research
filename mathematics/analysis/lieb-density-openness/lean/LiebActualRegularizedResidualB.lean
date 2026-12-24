import LiebActualSmoothPositivePart

/-! Globally smooth scalar approximations to the actual b of Lemma 4.
Using a smooth positive part of s²-r² keeps the radicand ≥ε² and
gives global uniform derivative bounds for fixed positive slack,
including signed approximating scalar fields. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
namespace LiebFiniteSpinSewing

def actualRegularizedBRadius (δ ε r s : ℝ) :=
  Real.sqrt (δ^2*s^2+(slackC δ)^2*actualSmoothPosPart ε (s^2-r^2)+ε^2)
def actualRegularizedB (δ ε r s : ℝ) := actualRegularizedBRadius δ ε r s-ε
def actualRegularizedBSJet (δ ε r s : ℝ) :=
  (δ^2+(slackC δ)^2*actualSmoothPosPartJet ε (s^2-r^2))*s / actualRegularizedBRadius δ ε r s
def actualRegularizedBRJet (δ ε r s : ℝ) :=
  -((slackC δ)^2*actualSmoothPosPartJet ε (s^2-r^2)*r)/actualRegularizedBRadius δ ε r s

theorem actual_regularized_B_rad_bounds (δ ε r s : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) :
    0<actualRegularizedBRadius δ ε r s ∧ ε≤actualRegularizedBRadius δ ε r s ∧
      δ*|s|≤actualRegularizedBRadius δ ε r s ∧
      0≤actualRegularizedB δ ε r s ∧ actualRegularizedB δ ε r s≤|s| := by
  let R := actualRegularizedBRadius δ ε r s
  have hPos := actual_smooth_pos_part_bounds ε (s^2-r^2) hε
  have hP : actualSmoothPosPart ε (s^2-r^2)≤s^2 := hPos.2.trans (max_le (by nlinarith [sq_nonneg r]) (sq_nonneg _))
  have hδsq : δ^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ hδ.le zero_le_one).mpr hδ1
  have hc : (slackC δ)^2=1-δ^2 := Real.sq_sqrt (by linarith)
  have hR2 : R^2=δ^2*s^2+(slackC δ)^2*actualSmoothPosPart ε (s^2-r^2)+ε^2 :=
    Real.sq_sqrt (by have hP0 := hPos.1; positivity)
  have hR0 : 0≤R := Real.sqrt_nonneg _
  have hRe : ε≤R := (sq_le_sq₀ hε.le hR0).mp (by nlinarith only [hR2,mul_nonneg (sq_nonneg δ) (sq_nonneg s),mul_nonneg (sq_nonneg (slackC δ)) hPos.1])
  have hRs : δ*|s|≤R := (sq_le_sq₀ (by positivity) hR0).mp (by
    rw [mul_pow,sq_abs,hR2]
    nlinarith only [mul_nonneg (sq_nonneg (slackC δ)) hPos.1,sq_nonneg ε])
  have hRmax : R≤|s|+ε := (sq_le_sq₀ hR0 (by positivity)).mp (by
    have h := mul_le_mul_of_nonneg_left hP (sq_nonneg (slackC δ))
    rw [hc] at h hR2
    nlinarith only [hR2,h,sq_abs s,mul_nonneg (abs_nonneg s) hε.le])
  exact ⟨hε.trans_le hRe,hRe,hRs,sub_nonneg.mpr hRe,by change R-ε≤|s|; linarith⟩

theorem actual_regularized_B_zero (δ ε : ℝ) (hε : 0<ε) :
    actualRegularizedB δ ε 0 0=0 := by
  unfold actualRegularizedB actualRegularizedBRadius
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,sub_self,add_zero,zero_add,
    (actual_smooth_pos_part_zero ε 0 hε le_rfl).1,Real.sqrt_sq hε.le]

theorem actual_regularized_B_derivative (δ ε : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε)
    (r s : ℝ→ℝ) (t dr ds : ℝ) (hr : HasDerivAt r dr t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun x=>actualRegularizedB δ ε (r x) (s x))
      (actualRegularizedBRJet δ ε (r t) (s t)*dr+actualRegularizedBSJet δ ε (r t) (s t)*ds) t := by
  have hp := (actual_smooth_pos_part_derivative ε ((s t)^2-(r t)^2) hε).comp t ((hs.pow 2).sub (hr.pow 2))
  have hd := ((((hs.pow 2).const_mul (δ^2)).add (hp.const_mul ((slackC δ)^2))).add_const (ε^2))
  have hpos : 0<δ^2*(s t)^2+(slackC δ)^2*actualSmoothPosPart ε ((s t)^2-(r t)^2)+ε^2 := by
    have hp0 := (actual_smooth_pos_part_bounds ε ((s t)^2-(r t)^2) hε).1
    positivity
  have hR := (hd.sqrt hpos.ne').sub_const ε
  convert hR using 1
  unfold actualRegularizedBRJet actualRegularizedBSJet actualRegularizedBRadius
  simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Function.comp_apply]
  have hn := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hn]
  ring

theorem actual_regularized_B_coefficient_bound (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ ε r s : ℝ,0<ε→
      |actualRegularizedBRJet δ ε r s|≤C ∧ |actualRegularizedBSJet δ ε r s|≤C := by
  obtain ⟨M,hM,hPos⟩ := actual_smooth_pos_part_jet_bound
  refine ⟨(1+M)/δ,by positivity,?_⟩
  intro ε r s hε
  let R := actualRegularizedBRadius δ ε r s
  let D := actualSmoothPosPartJet ε (s^2-r^2)
  have hB := actual_regularized_B_rad_bounds δ ε r s hδ hδ1 hε
  have hR : 0<R := hB.1
  have hsR : δ*|s|≤R := hB.2.2.1
  have hδsq : δ^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ hδ.le zero_le_one).mpr hδ1
  have hc : (slackC δ)^2≤1 := by
    unfold slackC
    rw [Real.sq_sqrt (by linarith : 0≤1-δ^2)]
    linarith [sq_nonneg δ]
  have hD : |D|≤M := hPos ε _ hε
  have hCD : (slackC δ)^2*|D|≤M := (mul_le_of_le_one_left (abs_nonneg _) hc).trans hD
  constructor
  · by_cases h : s^2-r^2≤0
    · unfold actualRegularizedBRJet
      rw [(actual_smooth_pos_part_zero ε _ hε h).2]
      simp
      positivity
    · have hrS : |r|≤|s| := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs,sq_abs]; linarith)
      change |(-((slackC δ)^2*D*r))/R|≤_
      rw [abs_div,abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hR.le]
      apply (div_le_div_iff₀ hR hδ).mpr
      have hA := mul_le_mul_of_nonneg_right hCD (abs_nonneg r)
      have hB := mul_le_mul_of_nonneg_left hrS (by linarith : 0≤M)
      nlinarith only [mul_le_mul_of_nonneg_right hA hδ.le,mul_le_mul_of_nonneg_right hB hδ.le,mul_le_mul_of_nonneg_left hsR (by linarith : 0≤M),hR.le]
  · change |(δ^2+(slackC δ)^2*D)*s/R|≤_
    rw [abs_div,abs_mul,abs_of_nonneg hR.le]
    apply (div_le_div_iff₀ hR hδ).mpr
    have hCoeff : |δ^2+(slackC δ)^2*D|≤1+M := by
      exact (abs_add_le ..).trans (by rw [abs_of_nonneg (sq_nonneg δ),abs_mul,abs_of_nonneg (sq_nonneg _)]; linarith)
    have hA := mul_le_mul_of_nonneg_right hCoeff (abs_nonneg s)
    nlinarith only [hA,mul_le_mul_of_nonneg_left hsR (by linarith : 0≤1+M),mul_le_mul_of_nonneg_right hA hδ.le]

#print axioms actual_regularized_B_rad_bounds
#print axioms actual_regularized_B_zero
#print axioms actual_regularized_B_derivative
#print axioms actual_regularized_B_coefficient_bound
end LiebFiniteSpinSewing
