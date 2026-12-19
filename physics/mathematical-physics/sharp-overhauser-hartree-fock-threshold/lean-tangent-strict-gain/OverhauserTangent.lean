import OverhauserAngular
import OverhauserCut
import OverhauserRotation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace OverhauserActual

def Jmeasure (U : ℝ) : Measure ℝ := volume.restrict (Ioc 0 U)

def linearCost (U : ℝ) (u : ℝ→ℝ) (occ slope : Bool→ℝ→ℝ) :=
  ∑ s, ∫ x, 2*occ s x*slope s x*(u x)^2 ∂Jmeasure U

def exchangeGain (U ε : ℝ) (u : ℝ→ℝ) (occ : Bool→ℝ→ℝ)
    (K : Bool→Bool→ℝ→ℝ→ℝ) :=
  ∑ s, ∑ t, (1/Real.pi)*(∫ x, ∫ y,
    occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y ∂Jmeasure U ∂Jmeasure U)

def firstMass (U : ℝ) (u : ℝ→ℝ) := ∫ x, u x ∂Jmeasure U

lemma cost_bound_of_occupations {U η : ℝ} (hU : 0<U) (hη : 0≤η)
    (u : ℝ→ℝ) (occ slope : Bool→ℝ→ℝ)
    (hA : ∀ s, ∀ᵐ x ∂Jmeasure U, u x≠0 → 0≤occ s x ∧ occ s x≤1)
    (hB : ∀ s, ∀ᵐ x ∂Jmeasure U, u x≠0 → slope s x≤1+η)
    (hI : ∀ s, Integrable (fun x => 2*occ s x*slope s x*(u x)^2) (Jmeasure U))
    (hU₂ : Integrable (fun x => (u x)^2) (Jmeasure U)) :
    linearCost U u occ slope ≤ 4*(1+η)*normSq U u := by
  have hh (s : Bool) : (∫ x, 2*occ s x*slope s x*(u x)^2 ∂Jmeasure U) ≤
      2*(1+η)*normSq U u := by
    have hm := integral_mono_ae (hI s) (hU₂.const_mul (2*(1+η)))
      (show (fun x => 2*occ s x*slope s x*(u x)^2) ≤ᵐ[Jmeasure U] (fun x => 2*(1+η)*(u x)^2) from by
        filter_upwards [hA s,hB s] with x ha hb
        by_cases hz : u x=0
        · simp [hz]
        have ha := ha hz
        have hb := hb hz
        have hx := mul_le_mul_of_nonneg_left hb ha.1
        have hx' := mul_le_mul_of_nonneg_right ha.2 (by linarith : 0≤1+η)
        have hz := mul_le_mul_of_nonneg_right (hx.trans (by simpa using hx')) (sq_nonneg (u x))
        nlinarith only [hz])
    rw [integral_const_mul] at hm
    simpa [normSq,Jmeasure,intervalIntegral.integral_of_le hU.le] using hm
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hh s)
  simp only [linearCost,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at h ⊢
  linarith only [h]

/-- Subtracting the finite constant in the genuine disk estimate leaves
exactly the Green quadratic form, rather than a supplied limiting gain. -/
lemma exchange_bound_of_kernel {U ε η M : ℝ} (hU : 0<U) (hε : 0<ε)
    (hη : 0≤η) (hη' : η≤1)
    (u : ℝ→ℝ) (occ : Bool→ℝ→ℝ) (K : Bool→Bool→ℝ→ℝ→ℝ)
    (hA : ∀ s, ∀ᵐ x ∂Jmeasure U, u x≠0 → 1-η≤occ s x)
    (hu : 0≤ᵐ[Jmeasure U] u)
    (hK : ∀ s t, ∀ᵐ x ∂Jmeasure U, ∀ᵐ y ∂Jmeasure U,
      0≤K s t x y ∧ min x y-ε*M ≤ ε/(2*Real.pi)*K s t x y)
    (hI : ∀ s t, ∀ᵐ x ∂Jmeasure U,
      Integrable (fun y => occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y) (Jmeasure U))
    (hII : ∀ s t, Integrable (fun x => ∫ y,
      occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y ∂Jmeasure U) (Jmeasure U))
    (hU₁ : Integrable u (Jmeasure U))
    (hIn : ∀ᵐ x ∂Jmeasure U, Integrable (fun y => min x y*u y) (Jmeasure U))
    (hOut : Integrable (fun x => u x*green U u x) (Jmeasure U)) :
    (4/Real.pi)*(1-η)^2*(quadratic U u-ε*M*(firstMass U u)^2) ≤ exchangeGain U ε u occ K := by
  have hh (s t : Bool) :
      (1-η)^2*(quadratic U u-ε*M*(firstMass U u)^2) ≤
      ∫ x, ∫ y, occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y ∂Jmeasure U ∂Jmeasure U := by
    have hm₀ : ∀ᵐ x ∂Jmeasure U,
        (1-η)^2*(u x*green U u x-ε*M*firstMass U u*u x) ≤
          ∫ y, occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y ∂Jmeasure U := by
      filter_upwards [hK s t,hI s t,hA s,hu,hIn] with x hk hi hax hux hin
      have ineq : ∀ᵐ y ∂Jmeasure U,
          (1-η)^2*(u x*(min x y*u y)-ε*M*u y*u x) ≤
            occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y := by
        filter_upwards [hk,hA t,hu] with y hy hay huy
        by_cases hz : u x=0
        · simp [hz]
        by_cases hw : u y=0
        · simp [hw]
        have hax := hax hz
        have hay := hay hw
        have hηn : 0≤1-η := by linarith
        have hp := mul_le_mul hax hay hηn (hηn.trans hax)
        have hkn : 0≤ε/(2*Real.pi)*K s t x y := mul_nonneg (by positivity) hy.1
        have hmul := mul_le_mul_of_nonneg_right hp hkn
        have hmin := mul_le_mul_of_nonneg_left hy.2 (sq_nonneg (1-η))
        have hprod := mul_le_mul_of_nonneg_right
          ((show (1-η)^2*(min x y-ε*M) ≤ (1-η)^2*(ε/(2*Real.pi)*K s t x y) from hmin).trans
            (by simpa [pow_two] using hmul)) (mul_nonneg hux huy)
        nlinarith only [hprod]
      have hL := (((hin.const_mul (u x)).sub ((hU₁.const_mul (ε*M)).mul_const (u x))).const_mul ((1-η)^2))
      have H := integral_mono_ae hL hi ineq
      rw [integral_const_mul] at H
      simp only [Pi.sub_apply] at H
      rw [integral_sub (f:=fun y => u x*(min x y*u y)) (g:=fun y => ε*M*u y*u x) (hin.const_mul (u x)) ((hU₁.const_mul (ε*M)).mul_const (u x)),
        integral_const_mul,integral_mul_const,integral_const_mul] at H
      simpa [green,firstMass,Jmeasure,intervalIntegral.integral_of_le hU.le] using H
    have hm := integral_mono_ae ((hOut.sub (hU₁.const_mul _)).const_mul _) (hII s t) hm₀
    rw [integral_const_mul] at hm
    simp only [Pi.sub_apply] at hm
    rw [integral_sub (f:=fun x => u x*green U u x) (g:=fun x => ε*M*firstMass U u*u x) hOut (hU₁.const_mul _),integral_const_mul] at hm
    simpa only [quadratic,intervalIntegral.integral_of_le hU.le,firstMass,pow_two,mul_assoc] using hm
  have hp : 0≤1/Real.pi := by positivity
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun s _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun t _ => mul_le_mul_of_nonneg_left (hh s t) hp))
  unfold exchangeGain
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at h
  convert h using 1 <;> ring

end OverhauserActual
