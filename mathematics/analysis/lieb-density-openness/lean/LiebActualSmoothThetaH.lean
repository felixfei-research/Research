import LiebActualSmoothMinimumPair

/-! Literal nonnegative smooth theta/h factors with regularized
denominator and smooth minimum, globally bounded at fixed positive
slack even for signed approximating roots. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

def actualSmoothTheta (δ ε κ r s : ℝ) :=
  slackC δ*actualSmoothMinPair κ r s/(actualSmoothPosPart κ r+ε)
def actualSmoothH (δ ε κ r s : ℝ) :=
  Real.sqrt (1-(actualSmoothTheta δ ε κ r s)^2)
def actualSmoothThetaR (δ ε κ r s : ℝ) :=
  slackC δ/(actualSmoothPosPart κ r+ε)*(actualSmoothMinRJet κ r s-
    (actualSmoothMinPair κ r s/(actualSmoothPosPart κ r+ε))*actualSmoothPosPartJet κ r)
def actualSmoothThetaS (δ ε κ r s : ℝ) :=
  slackC δ/(actualSmoothPosPart κ r+ε)*actualSmoothMinSJet κ r s
def actualSmoothHR (δ ε κ r s : ℝ) :=
  -(actualSmoothTheta δ ε κ r s/actualSmoothH δ ε κ r s)*actualSmoothThetaR δ ε κ r s
def actualSmoothHS (δ ε κ r s : ℝ) :=
  -(actualSmoothTheta δ ε κ r s/actualSmoothH δ ε κ r s)*actualSmoothThetaS δ ε κ r s

theorem actual_smooth_theta_h_bounds (δ ε κ r s : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (hκ : 0<κ) :
    0≤actualSmoothTheta δ ε κ r s ∧ actualSmoothTheta δ ε κ r s≤slackC δ ∧
    actualSmoothTheta δ ε κ r s≤1 ∧ δ≤actualSmoothH δ ε κ r s ∧ actualSmoothH δ ε κ r s≤1 := by
  have hA := actual_smooth_pos_part_bounds κ r hκ
  have hM := actual_smooth_min_pair_bounds κ r s hκ
  have hden : 0<actualSmoothPosPart κ r+ε := add_pos_of_nonneg_of_pos hA.1 hε
  have hc : 0≤slackC δ := Real.sqrt_nonneg _
  have hc1 : slackC δ≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg δ])
  have hc2 : (slackC δ)^2=1-δ^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)])
  have hT : 0≤actualSmoothTheta δ ε κ r s := div_nonneg (mul_nonneg hc hM.1) hden.le
  have hTC : actualSmoothTheta δ ε κ r s≤slackC δ := (div_le_iff₀ hden).mpr (mul_le_mul_of_nonneg_left (hM.2.trans (le_add_of_nonneg_right hε.le)) hc)
  have hT1 := hTC.trans hc1
  have hTH : (actualSmoothTheta δ ε κ r s)^2≤(slackC δ)^2 := (sq_le_sq₀ hT hc).mpr hTC
  have hRad : 0≤1-(actualSmoothTheta δ ε κ r s)^2 := sub_nonneg.mpr ((sq_le_sq₀ hT zero_le_one).mpr hT1 |>.trans_eq (by norm_num))
  have hH : δ≤actualSmoothH δ ε κ r s := (Real.le_sqrt hδ.le hRad).mpr (by linarith only [hTH,hc2])
  have hH1 : actualSmoothH δ ε κ r s≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (actualSmoothTheta δ ε κ r s)])
  exact ⟨hT,hTC,hT1,hH,hH1⟩

theorem actual_smooth_theta_h_derivative (δ ε κ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (hκ : 0<κ)
    (r s : ℝ→ℝ) (x dr ds : ℝ) (hr : HasDerivAt r dr x) (hs : HasDerivAt s ds x) :
    HasDerivAt (fun x=>actualSmoothTheta δ ε κ (r x) (s x))
      (actualSmoothThetaR δ ε κ (r x) (s x)*dr+actualSmoothThetaS δ ε κ (r x) (s x)*ds) x ∧
    HasDerivAt (fun x=>actualSmoothH δ ε κ (r x) (s x))
      (actualSmoothHR δ ε κ (r x) (s x)*dr+actualSmoothHS δ ε κ (r x) (s x)*ds) x := by
  have hden : 0<actualSmoothPosPart κ (r x)+ε := add_pos_of_nonneg_of_pos (actual_smooth_pos_part_bounds κ (r x) hκ).1 hε
  have hM := actual_smooth_min_pair_derivative κ hκ r s x dr ds hr hs
  have hR := ((actual_smooth_pos_part_derivative κ (r x) hκ).comp x hr).add_const ε
  have h := (hM.const_mul (slackC δ)).div hR hden.ne'
  have hT : HasDerivAt (fun x=>actualSmoothTheta δ ε κ (r x) (s x))
      (actualSmoothThetaR δ ε κ (r x) (s x)*dr+actualSmoothThetaS δ ε κ (r x) (s x)*ds) x := by
    convert h using 1
    simp only [actualSmoothThetaR,actualSmoothThetaS,Function.comp_apply]
    field_simp [hden.ne'] <;> ring
  have hB := actual_smooth_theta_h_bounds δ ε κ (r x) (s x) hδ hδ1 hε hκ
  have hh := hδ.trans_le hB.2.2.2.1
  have hRad : 0<1-(actualSmoothTheta δ ε κ (r x) (s x))^2 := by
    have hc2 : (slackC δ)^2=1-δ^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)])
    have hsq := (sq_le_sq₀ hB.1 (Real.sqrt_nonneg _)).mpr hB.2.1
    change (actualSmoothTheta δ ε κ (r x) (s x))^2≤(slackC δ)^2 at hsq
    nlinarith only [hc2,hsq,sq_pos_of_pos hδ]
  have hg := ((hT.pow 2).const_sub 1).sqrt hRad.ne'
  refine ⟨hT,?_⟩
  convert hg using 1
  change -(actualSmoothTheta δ ε κ (r x) (s x)/actualSmoothH δ ε κ (r x) (s x))*actualSmoothThetaR δ ε κ (r x) (s x)*dr+
    -(actualSmoothTheta δ ε κ (r x) (s x)/actualSmoothH δ ε κ (r x) (s x))*actualSmoothThetaS δ ε κ (r x) (s x)*ds=_
  simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  change _ = -(2*actualSmoothTheta δ ε κ (r x) (s x)*
    (actualSmoothThetaR δ ε κ (r x) (s x)*dr+actualSmoothThetaS δ ε κ (r x) (s x)*ds))/
     (2*actualSmoothH δ ε κ (r x) (s x))
  field_simp [hh.ne'] <;> ring

theorem actual_smooth_theta_h_continuous (δ ε κ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (hκ : 0<κ) :
    Continuous (fun p:ℝ×ℝ=>actualSmoothTheta δ ε κ p.1 p.2) ∧
    Continuous (fun p:ℝ×ℝ=>actualSmoothH δ ε κ p.1 p.2) ∧
    Continuous (fun p:ℝ×ℝ=>actualSmoothThetaR δ ε κ p.1 p.2) ∧
    Continuous (fun p:ℝ×ℝ=>actualSmoothThetaS δ ε κ p.1 p.2) ∧
    Continuous (fun p:ℝ×ℝ=>actualSmoothHR δ ε κ p.1 p.2) ∧
    Continuous (fun p:ℝ×ℝ=>actualSmoothHS δ ε κ p.1 p.2) := by
  obtain ⟨hM,hMR,hMS⟩ := actual_smooth_min_pair_continuous κ hκ
  have hP : Continuous (actualSmoothPosPart κ) := continuous_iff_continuousAt.mpr fun x=>(actual_smooth_pos_part_derivative κ x hκ).continuousAt
  let D (p:ℝ×ℝ) := actualSmoothPosPart κ p.1+ε
  have hD : Continuous D := (hP.comp continuous_fst).add continuous_const
  have hDn p : D p≠0 := (add_pos_of_nonneg_of_pos (actual_smooth_pos_part_bounds κ p.1 hκ).1 hε).ne'
  have hT : Continuous (fun p:ℝ×ℝ=>actualSmoothTheta δ ε κ p.1 p.2) := (continuous_const.mul hM).div hD hDn
  have hH : Continuous (fun p:ℝ×ℝ=>actualSmoothH δ ε κ p.1 p.2) := Real.continuous_sqrt.comp (continuous_const.sub (hT.pow 2))
  have hHN (p:ℝ×ℝ) : actualSmoothH δ ε κ p.1 p.2≠0 := (hδ.trans_le (actual_smooth_theta_h_bounds δ ε κ p.1 p.2 hδ hδ1 hε hκ).2.2.2.1).ne'
  have hTR : Continuous (fun p:ℝ×ℝ=>actualSmoothThetaR δ ε κ p.1 p.2) :=
    (continuous_const.div hD hDn).mul (hMR.sub ((hM.div hD hDn).mul ((actual_smooth_pos_part_jet_continuous κ).comp continuous_fst)))
  have hTS : Continuous (fun p:ℝ×ℝ=>actualSmoothThetaS δ ε κ p.1 p.2) := (continuous_const.div hD hDn).mul hMS
  exact ⟨hT,hH,hTR,hTS,((hT.div hH hHN).neg).mul hTR,((hT.div hH hHN).neg).mul hTS⟩

#print axioms actual_smooth_theta_h_bounds
#print axioms actual_smooth_theta_h_derivative
#print axioms actual_smooth_theta_h_continuous
end LiebFiniteSpinSewing
