import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory Set Real Filter
noncomputable section
namespace BaurAnnulus

def a : ℝ := ((2:ℝ)^128)⁻¹
def b : ℝ := 3+a
def L : ℝ := Real.log (1/a)
def h (x : ℝ) : ℝ := 1-x/b
def eta0 (x : ℝ) : ℝ := min 1 (Real.log (x/a)/L)
def etaTail (x : ℝ) : ℝ := 1-a/x
def w (m : ℕ) (x : ℝ) : ℝ := x^m*Real.exp (-x)
def mass (m : ℕ) (η : ℝ→ℝ) : ℝ := ∫ x in Icc a b, w m x*h x*(η x)^2

theorem a_pos : 0<a := by unfold a; positivity
theorem a_le_half : a≤1/2 := by unfold a; norm_num
theorem a_lt_one : a<1 := by linarith [a_le_half]
theorem b_bounds : 3≤b ∧ b<4 := by unfold b; constructor <;> linarith [a_pos,a_lt_one]
theorem L_ge64 : 64≤L := by
  have hl := Real.one_sub_inv_le_log_of_pos (show 0<(2:ℝ) by norm_num)
  have he : L=128*Real.log 2 := by
    unfold L a
    rw [one_div,inv_inv,Real.log_pow]
    norm_num
  norm_num at hl
  linarith
theorem L_pos : 0<L := by linarith only [L_ge64]

theorem exp_neg_two_ge : (1:ℝ)/9≤Real.exp (-2) := by
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0<(8:ℝ)/7 by norm_num)
  have hl : 1/8≤Real.log (8/7) := by norm_num at hlog ⊢; exact hlog
  have hlog' : 2≤Real.log (((8:ℝ)/7)^16) := by rw [Real.log_pow]; norm_num; linarith
  have hcmp : ((8:ℝ)/7)^16≤9 := by norm_num
  have h9 := Real.log_le_log (show 0<((8:ℝ)/7)^16 by positivity) hcmp
  have he : Real.exp 2≤9 := by
    calc
      _ ≤ Real.exp (Real.log 9) := Real.exp_le_exp.mpr (hlog'.trans h9)
      _ = _ := Real.exp_log (by norm_num)
  rw [Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) he

theorem h_nonneg {x : ℝ} (hx : x∈Icc a b) : 0≤h x := by
  unfold h
  exact sub_nonneg.mpr ((div_le_one (by linarith [b_bounds.1])).mpr hx.2)

theorem h_le_one {x : ℝ} (hx : x∈Icc a b) : h x≤1 := by
  unfold h
  have hx0 : 0≤x := a_pos.le.trans hx.1
  have hb0 : 0≤b := by linarith [b_bounds.1]
  exact sub_le_self _ (div_nonneg hx0 hb0)

theorem middle_subset : Icc (1:ℝ) 2⊆Icc a b := by
  intro x hx
  exact ⟨a_lt_one.le.trans hx.1,hx.2.trans (by linarith [b_bounds.1])⟩

theorem h_middle {x : ℝ} (hx : x∈Icc (1:ℝ) 2) : 1/3≤h x := by
  unfold h
  have hb : 0<b := by linarith [b_bounds.1]
  have hh : x/b≤2/3 := (div_le_iff₀ hb).mpr (by linarith only [hx.2,b_bounds.1])
  linarith

theorem exp_middle {x : ℝ} (hx : x∈Icc (1:ℝ) 2) : 1/9≤Real.exp (-x) :=
  exp_neg_two_ge.trans (Real.exp_le_exp.mpr (by linarith only [hx.2]))

theorem eta0_middle {x : ℝ} (hx : x∈Icc (1:ℝ) 2) : eta0 x=1 := by
  unfold eta0
  apply min_eq_left
  apply (le_div_iff₀ L_pos).mpr
  rw [one_mul]
  unfold L
  apply Real.log_le_log (div_pos one_pos a_pos)
  exact div_le_div_of_nonneg_right hx.1 a_pos.le

theorem etaTail_middle {x : ℝ} (hx : x∈Icc (1:ℝ) 2) : 1/2≤etaTail x := by
  unfold etaTail
  have hx0 : 0<x := by linarith only [hx.1]
  have he : a/x≤1/2 := (div_le_iff₀ hx0).mpr (by linarith only [a_le_half,hx.1])
  linarith

theorem mass_integrand_nonneg (m : ℕ) (η : ℝ→ℝ) {x : ℝ}
    (hx : x∈Icc a b) : 0≤w m x*h x*(η x)^2 := by
  unfold w
  have hx0 : 0≤x := a_pos.le.trans hx.1
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_nonneg _)) (h_nonneg hx)) (sq_nonneg _)

theorem actual_mass_lower (m : ℕ) (η : ℝ→ℝ) (q : ℝ) (hq : 0≤q)
    (hη : ∀ x∈Icc (1:ℝ) 2, q≤η x)
    (hi : IntegrableOn (fun x => w m x*h x*(η x)^2) (Icc a b)) :
    (q^2)/27≤mass m η := by
  let f := fun x => w m x*h x*(η x)^2
  have hc : IntegrableOn (fun _ : ℝ => q^2/27) (Icc (1:ℝ) 2) := by
    exact continuousOn_const.integrableOn_Icc
  have hf : IntegrableOn f (Icc (1:ℝ) 2) := hi.mono_set middle_subset
  have hl : (∫ _x in Icc (1:ℝ) 2,q^2/27) ≤ ∫ x in Icc (1:ℝ) 2,f x := by
    apply setIntegral_mono_on hc hf measurableSet_Icc
    intro x hx
    have hx0 : 0≤x := by linarith only [hx.1]
    have hxpow : 1≤x^m := one_le_pow₀ hx.1
    have he := exp_middle hx
    have hh := h_middle hx
    have hq2 : q^2≤(η x)^2 := pow_le_pow_left₀ hq (hη x hx) 2
    unfold f w
    calc
      q^2/27 = 1*(1/9)*(1/3)*q^2 := by ring
      _ ≤ x^m*Real.exp (-x)*h x*(η x)^2 := by
        gcongr
        all_goals positivity
  have hI : (∫ _x in Icc (1:ℝ) 2,q^2/27)=q^2/27 := by
    rw [setIntegral_const,Measure.real,Real.volume_Icc]
    norm_num [smul_eq_mul]
  rw [hI] at hl
  have hnn : 0≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mass_integrand_nonneg m η hx
  have hsub : Icc (1:ℝ) 2 ≤ᶠ[ae volume] Icc a b :=
    Eventually.of_forall middle_subset
  exact hl.trans (setIntegral_mono_set hi hnn hsub)

theorem exact_mass0_lower (hi : IntegrableOn (fun x => w 0 x*h x*(eta0 x)^2) (Icc a b)) :
    1/27≤mass 0 eta0 := by
  convert actual_mass_lower 0 eta0 1 (by norm_num) (fun x hx => (eta0_middle hx).ge) hi using 1 <;> norm_num

theorem exact_mass_tail_lower (m : ℕ)
    (hi : IntegrableOn (fun x => w m x*h x*(etaTail x)^2) (Icc a b)) :
    1/108≤mass m etaTail := by
  convert actual_mass_lower m etaTail (1/2) (by norm_num) (fun x hx => etaTail_middle hx) hi using 1 <;> norm_num

#print axioms exp_neg_two_ge
#print axioms L_ge64
#print axioms actual_mass_lower
#print axioms exact_mass0_lower
#print axioms exact_mass_tail_lower
end BaurAnnulus
