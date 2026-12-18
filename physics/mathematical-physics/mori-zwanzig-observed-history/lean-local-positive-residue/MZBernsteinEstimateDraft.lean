import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory
open scoped unitInterval Interval Topology BigOperators

namespace MZResidue.Bernstein

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Exact second-order Banach Taylor bound, including the factor 1/2. -/
theorem norm_taylor_exact (f f₁ f₂ : ℝ → B) (H : ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, ‖f₂ x‖ ≤ H)
    (x z : I) : ‖f z - f x - ((z:ℝ)-(x:ℝ)) • f₁ x‖ ≤ H/2*((z:ℝ)-(x:ℝ))^2 := by
  let δ : ℝ := (z:ℝ)-(x:ℝ)
  let p := fun u : ℝ => (x:ℝ)+u*δ
  have hp (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : p u ∈ Icc (0:ℝ) 1 := by
    have h₀ := x.property
    have h₁ := z.property
    have he : p u = (1-u)*(x:ℝ)+u*(z:ℝ) := by dsimp [p,δ]; ring
    rw [he]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) h₀.1) (mul_nonneg hu.1 h₁.1),?_⟩
    calc
      _ ≤ (1-u)*1+u*1 := add_le_add
        (mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.mpr hu.2))
        (mul_le_mul_of_nonneg_left h₁.2 hu.1)
      _ = 1 := by ring
  let g := fun u : ℝ => f (p u)-f x-u • (δ • f₁ x)
  let g₁ := fun u : ℝ => δ • (f₁ (p u)-f₁ x)
  have hpd (u : ℝ) : HasDerivAt p δ u := by
    simpa [p] using ((hasDerivAt_id u).mul_const δ).const_add (x:ℝ)
  have hgd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt g (g₁ u) u := by
    have hd := (hf (p u) (hp u hu)).scomp u (hpd u)
    simpa [g,g₁,smul_sub] using (hd.sub_const (f x)).sub ((hasDerivAt_id u).smul_const (δ • f₁ x))
  have hg₁ : ContinuousOn g₁ (Icc (0:ℝ) 1) := by
    have hfc : ContinuousOn f₁ (Icc (0:ℝ) 1) :=
      fun u hu => (hf₁ u hu).continuousAt.continuousWithinAt
    have hpc : ContinuousOn p (Icc (0:ℝ) 1) := by unfold p; fun_prop
    exact ((hfc.comp hpc hp).sub continuousOn_const).const_smul δ
  have hi : IntervalIntegrable g₁ volume 0 1 := hg₁.intervalIntegrable_of_Icc zero_le_one
  have hb₁ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖g₁ u‖ ≤ (H*δ^2)*u := by
    have hz := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hf₁ v hv).hasDerivWithinAt) hb (convex_Icc _ _) x.property (hp u hu)
    have he : p u-(x:ℝ)=u*δ := by unfold p; ring
    rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg hu.1] at hz
    unfold g₁
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |δ| * (H*(u * |δ|)) := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ = _ := by rw [←sq_abs δ]; ring
  have hInt : (∫ u : ℝ in 0..1, g₁ u)=g 1-g 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    intro u hu
    exact hgd u (by simpa only [uIcc_of_le zero_le_one] using hu)
  have hzero : g 0 = 0 := by simp [g,p]
  have hone : g 1 = f z-f x-δ • f₁ x := by
    have he : p 1 = z := by dsimp [p,δ]; ring
    simp [g,he]
  rw [hzero,sub_zero,hone] at hInt
  rw [show (z:ℝ)-(x:ℝ)=δ by rfl,←hInt]
  calc
    _ ≤ ∫ u : ℝ in 0..1, ‖g₁ u‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u : ℝ in 0..1, (H*δ^2)*u :=
      intervalIntegral.integral_mono_on zero_le_one hi.norm
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hb₁
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id]; ring

private theorem basis_mean (n : ℕ) (hn : n ≠ 0) (x : I) :
    (∑ k : Fin (n+1), bernstein n k x * (bernstein.z k : ℝ)) = x := by
  have he := congrArg (Polynomial.aeval (x:ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
  have hh : (∑ k : Fin (n+1), bernstein n k x * (k:ℝ)) = (n:ℝ)*x := by
    simpa [Finset.sum_range,bernstein_apply,nsmul_eq_mul,bernsteinPolynomial,mul_comm,mul_left_comm,mul_assoc] using he
  simp only [bernstein.z,Subtype.coe_mk]
  calc
    _ = (∑ k : Fin (n+1), bernstein n k x * (k:ℝ))/(n:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [hh]; field_simp

noncomputable def approximation (n : ℕ) (f : ℝ → B) (x : I) : B :=
  ∑ k : Fin (n+1), bernstein n k x • f (bernstein.z k)

/-- Literal (M.15), with Bernstein samples at the actual equidistant points. -/
theorem exact_bernstein_error (n : ℕ) (hn : n ≠ 0) (f f₁ f₂ : ℝ → B) (H : ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, ‖f₂ x‖ ≤ H)
    (x : I) : ‖approximation n f x-f x‖ ≤ H/(2*n)*(x:ℝ)*(1-x) := by
  let w := fun k : Fin (n+1) => bernstein n k x
  let d := fun k : Fin (n+1) => (bernstein.z k : ℝ)-(x:ℝ)
  let R := fun k : Fin (n+1) => f (bernstein.z k)-f x-d k • f₁ x
  have hw : ∑ k,w k = 1 := bernstein.probability _ _
  have hd : ∑ k,w k*d k = 0 := by
    simp only [d,w,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    rw [basis_mean n hn,bernstein.probability,one_mul,sub_self]
  have hR : approximation n f x-f x = ∑ k,w k • R k := by
    simp only [R,smul_sub,smul_smul,Finset.sum_sub_distrib,←Finset.sum_smul,hw,hd,one_smul,zero_smul,sub_zero]
    rfl
  rw [hR]
  calc
    _ ≤ ∑ k,‖w k • R k‖ := norm_sum_le _ _
    _ ≤ ∑ k,w k*(H/2*(d k)^2) := by
      apply Finset.sum_le_sum
      intro k _
      have hpos : 0≤w k := bernstein_nonneg
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (norm_taylor_exact f f₁ f₂ H hf hf₁ hb x (bernstein.z k)) hpos
    _ = _ := by
      have hv := bernstein.variance hn x
      calc
        _ = (H/2)*(∑ k,(x-(bernstein.z k : ℝ))^2*bernstein n k x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [w,d]
          ring
        _ = _ := by rw [hv]; ring

#print axioms exact_bernstein_error

end MZResidue.Bernstein
