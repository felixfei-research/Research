import CaflischInfluence
import Mathlib.Probability.Moments.Variance
open Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace
namespace CaflischStokes
variable {ι H Ω : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace Ω]

theorem square_of_mean_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ)
    (hF : Integrable F μ) (hF2 : Integrable (fun x => (F x)^2) μ) :
    (∫ x,F x ∂μ)^2 ≤ ∫ x,(F x)^2 ∂μ := by
  let m := ∫ x,F x ∂μ
  have hI := integral_nonneg (μ := μ) (f := fun x => (F x-m)^2) (fun _ => sq_nonneg _)
  simp_rw [show ∀ x, (F x-m)^2 = (F x)^2 - 2*m*F x+m^2 by intro; ring] at hI
  have hplus := integral_add' (hF2.sub (hF.const_mul (2*m))) (integrable_const (m^2) (μ := μ))
  simp only [Pi.add_apply,Pi.sub_apply] at hplus
  rw [hplus, integral_sub hF2 (hF.const_mul (2*m)),integral_const_mul,integral_const] at hI
  simp only [measureReal_univ_eq_one,one_smul] at hI
  change 0 ≤ (∫ x,F x^2 ∂μ) - 2*m*m+m^2 at hI
  nlinarith

theorem trial_energy_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → H) {P B : ℝ} (hP : 0 ≤ P) (hB : 0 < B)
    (hu : Integrable (fun x => ‖u x‖^2) μ)
    (hF : Integrable (fun x => ⟪u x,v x⟫_ℝ) μ)
    (hF2 : Integrable (fun x => (⟪u x,v x⟫_ℝ)^2) μ)
    (hV : ∀ᵐ x ∂μ, ‖v x‖^2 ≤ B)
    (hForce : P ≤ ∫ x, ⟪u x,v x⟫_ℝ ∂μ) :
    P^2/B ≤ ∫ x, ‖u x‖^2 ∂μ := by
  have h₁ := (pow_le_pow_left₀ hP hForce 2).trans
    (square_of_mean_bound μ _ hF hF2)
  have h₂ : (∫ x, (⟪u x,v x⟫_ℝ)^2 ∂μ) ≤ B*∫ x, ‖u x‖^2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hF2 (hu.const_mul _) ?_
    filter_upwards [hV] with x hx
    have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u x) (v x)) 2
    rw [sq_abs,mul_pow] at hi
    exact hi.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hx (sq_nonneg ‖u x‖))
  exact (div_le_iff₀ hB).2 (by nlinarith only [h₁.trans h₂])

noncomputable def diagCost (b : ℝ) (f : ι → ℝ) (S : ι → Bool) (g r : ι → H) :=
  ∑ i, if S i then f i^2*(b*‖g i‖^2+⟪r i,g i⟫_ℝ) else 0

theorem reciprocal_influence_lower
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b p : ℝ) (f : ι → ℝ)
    (S : Ω → ι → Bool) (g r : Ω → ι → H) (D : ι → ι → ℝ) {L E G D₀ : ℝ}
    (hL : 0 < L)
    (hInt : ∀ i j, Integrable (fun x => correctedInfluence b (S x) (g x) (r x) i j) μ)
    (hCampbell : ∀ i j, (∫ x, correctedInfluence b (S x) (g x) (r x) i j ∂μ) = p^2*D i j)
    (hu : Integrable (fun x => ‖response f (S x) (g x)‖^2) μ)
    (hv : Integrable (fun x => ‖response f (S x) (r x)‖^2) μ)
    (hd : Integrable (fun x => diagCost b f (S x) (g x) (r x)) μ)
    (hmax : (∫ x, ‖response f (S x) (g x)‖^2 ∂μ) ≤ G)
    (hcor : (∫ x, ‖response f (S x) (r x)‖^2 ∂μ) ≤ E)
    (hdiag : (∫ x, diagCost b f (S x) (g x) (r x) ∂μ) ≤ D₀) :
    b*(∫ x, ‖response f (S x) (g x)‖^2 ∂μ) - G/(2*L)-L*E/2-D₀ ≤
      p^2*(∑ i,∑ j, f i*D i j*f j) := by
  rw [expected_finite_influence μ b p f S g r D hInt hCampbell]
  let Gx (x) := ‖response f (S x) (g x)‖^2
  let Ex (x) := ‖response f (S x) (r x)‖^2
  let Dx (x) := diagCost b f (S x) (g x) (r x)
  change _ ≤ ∫ x, b*Gx x + ⟪response f (S x) (r x),response f (S x) (g x)⟫_ℝ - Dx x ∂μ
  have hpt (x : Ω) : b*Gx x - (1/(2*L))*Gx x - (L/2)*Ex x - Dx x ≤
      b*Gx x + ⟪response f (S x) (r x),response f (S x) (g x)⟫_ℝ - Dx x := by
    let a := ‖response f (S x) (g x)‖
    let q := ‖response f (S x) (r x)‖
    have hinner := abs_real_inner_le_norm (response f (S x) (r x)) (response f (S x) (g x))
    have hb : -q*a ≤ ⟪response f (S x) (r x),response f (S x) (g x)⟫_ℝ := by
      have h := neg_abs_le ⟪response f (S x) (r x),response f (S x) (g x)⟫_ℝ
      dsimp [a,q] at *
      linarith
    have hym : q*a ≤ (1/(2*L))*a^2+(L/2)*q^2 := by
      calc
        _ ≤ (a^2+L^2*q^2)/(2*L) :=
          (le_div_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg (a-L*q)])
        _ = _ := by field_simp [hL.ne'] <;> ring
    dsimp [Gx,Ex,a,q] at hym
    linarith
  have hLeft : Integrable (fun x => b*Gx x - (1/(2*L))*Gx x - (L/2)*Ex x - Dx x) μ :=
    (((hu.const_mul _).sub (hu.const_mul _)).sub (hv.const_mul _)).sub hd
  have hRight : Integrable (fun x =>
      b*Gx x + ⟪response f (S x) (r x),response f (S x) (g x)⟫_ℝ - Dx x) μ := by
    simp_rw [show ∀ x : Ω, b*Gx x + ⟪response f (S x) (r x),response f (S x) (g x)⟫_ℝ - Dx x =
        ∑ i,∑ j, f i*correctedInfluence b (S x) (g x) (r x) i j*f j from
      fun x => (pointwise_reciprocal_expansion b f (S x) (g x) (r x)).symm]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      ((hInt i j).const_mul _).mul_const _
  refine le_trans ?_ (integral_mono hLeft hRight hpt)
  have hun : Integrable Gx μ := hu
  have hvn : Integrable Ex μ := hv
  have hdn : Integrable Dx μ := hd
  have H₀ := integral_sub' (((hun.const_mul b).sub (hun.const_mul (1/(2*L)))).sub (hvn.const_mul (L/2))) hdn
  have H₁ := integral_sub' ((hun.const_mul b).sub (hun.const_mul (1/(2*L)))) (hvn.const_mul (L/2))
  have H₂ := integral_sub' (hun.const_mul b) (hun.const_mul (1/(2*L)))
  simp only [Pi.sub_apply] at H₀ H₁ H₂
  rw [H₀,H₁,H₂]
  simp_rw [integral_const_mul]
  have h₁ := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 1/(2*L) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hcor (show 0 ≤ L/2 by positivity)
  dsimp [Gx,Ex,Dx]
  linarith [show (1/(2*L))*G = G/(2*L) by ring,show (L/2)*E = L*E/2 by ring]

end CaflischStokes
