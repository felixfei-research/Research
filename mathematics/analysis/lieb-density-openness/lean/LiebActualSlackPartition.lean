import LiebFiniteSpinSewing

/-! The literal slack partition (3) in the strong density lifting proof.
The pointwise identities and slack lower bounds include zero fibres and
the actual residual b, not abstract arbitrary factors. -/

open Set MeasureTheory
open scoped BigOperators Topology

namespace LiebFiniteSpinSewing
noncomputable section

def slackC (δ : ℝ) := Real.sqrt (1-δ^2)
def slackTheta (δ r s : ℝ) :=
  if 0<r then slackC δ*min r s/r else 0
def slackH (δ r s : ℝ) := Real.sqrt (1-(slackTheta δ r s)^2)
def slackB (δ r s : ℝ) := Real.sqrt (s^2-(slackC δ)^2*(min r s)^2)

theorem actual_slack_partition_bounds
    (δ r s : ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1) (hr : 0≤r) (hs : 0≤s) :
    0≤slackTheta δ r s ∧ slackTheta δ r s≤1 ∧
    0≤slackH δ r s ∧ slackH δ r s≤1 ∧
    (slackTheta δ r s)^2+(slackH δ r s)^2=1 ∧
    δ≤slackH δ r s ∧ δ*s≤slackB δ r s ∧ slackB δ r s≤s ∧
    (slackTheta δ r s)^2*r^2+(slackB δ r s)^2=s^2 := by
  let c := slackC δ
  let a := slackTheta δ r s
  let h := slackH δ r s
  let b := slackB δ r s
  let m := min r s
  have hc₀ : 0≤c := Real.sqrt_nonneg _
  have hδsq : δ^2≤1 := by nlinarith [sq_nonneg δ, mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hcSq : c^2=1-δ^2 := Real.sq_sqrt (sub_nonneg.mpr hδsq)
  have hc₁ : c≤1 := by nlinarith [sq_nonneg δ,sq_nonneg (c-1)]
  have hm₀ : 0≤m := le_min hr hs
  have hmr : m≤r := min_le_left _ _
  have hms : m≤s := min_le_right _ _
  have ha₀ : 0≤a := by
    dsimp [a,slackTheta]
    split_ifs with hR
    · exact div_nonneg (mul_nonneg hc₀ hm₀) hR.le
    · exact le_rfl
  have haC : a≤c := by
    dsimp [a,slackTheta]
    split_ifs with hR
    · exact (div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left hmr hc₀)
    · exact hc₀
  have ha₁ := haC.trans hc₁
  have haSq : a^2≤c^2 := (sq_le_sq₀ ha₀ hc₀).mpr haC
  have haSq₁ : a^2≤1 := by linarith only [haSq,hcSq,sq_nonneg δ]
  have hh₀ : 0≤h := Real.sqrt_nonneg _
  have hhSq : h^2=1-a^2 := Real.sq_sqrt (sub_nonneg.mpr haSq₁)
  have hh₁ : h≤1 := by nlinarith [sq_nonneg a,sq_nonneg (h-1)]
  have hδh : δ≤h := (sq_le_sq₀ hδ hh₀).mp (by linarith only [haSq,hcSq,hhSq])
  have hmSq : m^2≤s^2 := (sq_le_sq₀ hm₀ hs).mpr hms
  have hcSqNN : 0≤c^2 := sq_nonneg _
  have hbRad : 0≤s^2-c^2*m^2 := by
    have h := mul_le_mul_of_nonneg_left hmSq hcSqNN
    have h' : c^2*s^2≤s^2 := by
      rw [hcSq]
      nlinarith only [mul_nonneg (sq_nonneg δ) (sq_nonneg s)]
    linarith only [h,h']
  have hb₀ : 0≤b := Real.sqrt_nonneg _
  have hbSq : b^2=s^2-c^2*m^2 := Real.sq_sqrt hbRad
  have hbS : b≤s := (sq_le_sq₀ hb₀ hs).mp (by nlinarith only [hbSq,mul_nonneg hcSqNN (sq_nonneg m)])
  have hδb : δ*s≤b := by
    apply (sq_le_sq₀ (mul_nonneg hδ hs) hb₀).mp
    have h := mul_le_mul_of_nonneg_left hmSq hcSqNN
    rw [mul_pow,hbSq]
    rw [hcSq] at h
    nlinarith only [h,hcSq]
  have har : a*r=c*m := by
    by_cases hR : 0<r
    · dsimp [a,slackTheta,c,m]
      rw [if_pos hR]
      field_simp
    · have hr₀ : r=0 := le_antisymm (le_of_not_gt hR) hr
      simp [a,slackTheta,hR,hr₀,m,min_eq_left hs]
  have hMass : a^2*r^2+b^2=s^2 := by
    rw [←mul_pow,har,mul_pow,hbSq]
    ring
  exact ⟨ha₀,ha₁,hh₀,hh₁,by linarith only [hhSq],hδh,hδb,hbS,hMass⟩

theorem actual_slack_B_mass_upper
    (δ r s : ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1) (hr : 0≤r) (hs : 0≤s) :
    (slackB δ r s)^2≤δ^2*s^2+2*s*|s-r| := by
  let m := min r s
  let c := slackC δ
  have hδsq : δ^2≤1 := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hcSq : c^2=1-δ^2 := Real.sq_sqrt (sub_nonneg.mpr hδsq)
  have hm₀ : 0≤m := le_min hr hs
  have hmS : m≤s := min_le_right _ _
  have hmSq : m^2≤s^2 := (sq_le_sq₀ hm₀ hs).mpr hmS
  have hRad : 0≤s^2-c^2*m^2 := by
    rw [hcSq]
    nlinarith only [hmSq,mul_nonneg (sq_nonneg δ) (sq_nonneg m)]
  have hb : (slackB δ r s)^2=s^2-c^2*m^2 := Real.sq_sqrt hRad
  have hDiff : s-m≤|s-r| := by
    dsimp [m]
    rcases le_or_gt r s with h|h
    · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h.le,sub_self]
      exact abs_nonneg _
  have hprod : s^2-m^2≤2*s*|s-r| := by
    calc
      _ = (s-m)*(s+m) := by ring
      _ ≤ |s-r| *(2*s) := mul_le_mul hDiff (by linarith only [hmS]) (by positivity) (abs_nonneg _)
      _ = _ := by ring
  rw [hb,hcSq]
  have hδM := mul_le_mul_of_nonneg_left hmSq (sq_nonneg δ)
  linarith only [hprod,hδM,show s^2-(1-δ^2)*m^2=(s^2-m^2)+δ^2*m^2 by ring]

#print axioms actual_slack_partition_bounds
#print axioms actual_slack_B_mass_upper

end
end LiebFiniteSpinSewing
