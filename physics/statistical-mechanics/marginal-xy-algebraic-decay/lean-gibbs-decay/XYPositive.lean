import XYPosAlgebra
import Mathlib.Analysis.SpecialFunctions.Exponential
open Set MeasureTheory Filter Complex
open scoped Topology
noncomputable section
namespace MarginalXY

def siteCharge {n : ℕ} (x : Fin n) (i : Fin n) : ℤ := if i=x then 1 else 0

lemma char_siteCharge {n : ℕ} (x : Fin n) (θ : Fin n → ℝ) :
    character (siteCharge x) θ = Complex.exp ((θ x : ℂ)*I) := by
  unfold character character1 siteCharge
  rw [Finset.prod_eq_single x]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

lemma char_pair {n : ℕ} (x y : Fin n) (θ : Fin n → ℝ) :
    character (siteCharge x-siteCharge y) θ = Complex.exp (I*((θ x:ℂ)-(θ y:ℂ))) := by
  have h := character_mul (siteCharge x-siteCharge y) (siteCharge y) θ
  rw [sub_add_cancel, char_siteCharge,char_siteCharge] at h
  apply (mul_right_cancel₀ (Complex.exp_ne_zero ((θ y:ℂ)*I)))
  rw [h, ← Complex.exp_add]
  congr 1
  ring

lemma fourier_energy {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ p ∈ bonds n, 0 ≤ K p.1 p.2) :
    FourierPos (fun θ => energy K (fun i => (θ i:ℂ))) := by
  unfold energy
  apply fourier_sum
  intro p hp
  have hc : 0 ≤ K p.1 p.2/2 := by linarith [hK p hp]
  have hh := (fourier_single (K p.1 p.2/2) hc (siteCharge p.1-siteCharge p.2)).add
    (fourier_single (K p.1 p.2/2) hc (siteCharge p.2-siteCharge p.1))
  convert hh using 1
  funext θ
  dsimp only
  rw [char_pair,char_pair,Complex.cos]
  push_cast
  congr 1 <;> ring

def numeratorTaylor {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) (L : ℕ)
    (θ : Fin n → ℝ) : ℂ :=
  character (siteCharge x-siteCharge y) θ *
    ∑ m ∈ Finset.range L, (energy K (fun i => (θ i:ℂ)))^m / m.factorial

lemma numeratorTaylor_fourier {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) (L : ℕ)
    (hK : ∀ p ∈ bonds n, 0 ≤ K p.1 p.2) : FourierPos (numeratorTaylor K x y L) := by
  apply (show FourierPos (character (siteCharge x-siteCharge y)) by
    simpa using fourier_single 1 zero_le_one (siteCharge x-siteCharge y)).mul
  refine fourier_sum _ _ (fun m _ => ?_)
  have hc : 0 ≤ (m.factorial:ℝ)⁻¹ := by positivity
  have hh := (fourier_pow (fourier_energy K hK) m).mul (fourier_const (n:=n) _ hc)
  simpa [div_eq_mul_inv] using hh

lemma norm_character1 (k : ℤ) (t : ℝ) : ‖character1 k t‖ = 1 := by
  unfold character1
  rw [show (k:ℂ)*(t:ℂ)*I = ((k:ℝ)*t : ℝ)*I by push_cast; rfl]
  exact Complex.norm_exp_ofReal_mul_I _

theorem numerator_taylor_tendsto {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) :
    Tendsto (fun L => ∫ θ, numeratorTaylor K x y L θ ∂angleProduct n) atTop
      (𝓝 (∫ θ, numerator K x y (fun i => (θ i:ℂ)) ∂angleProduct n)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (budget K))
  · intro L
    apply Continuous.aestronglyMeasurable
    unfold numeratorTaylor energy
    apply Continuous.mul (character_continuous _)
    fun_prop
  · exact integrable_const _
  · intro L
    filter_upwards with θ
    have hE : energy K (fun i => (θ i:ℂ)) = (realEnergy K θ:ℂ) := by
      unfold energy realEnergy
      push_cast
      rfl
    have hB : ‖energy K (fun i => (θ i:ℂ))‖ ≤ budget K := by
      rw [hE,Complex.norm_real,Real.norm_eq_abs]
      exact energy_abs_le K θ
    unfold numeratorTaylor
    rw [norm_mul,char_pair,Complex.norm_exp]
    have hre : (I * ((θ x:ℂ)-(θ y:ℂ))).re = 0 := by simp [Complex.mul_re,Complex.sub_im]
    rw [hre,Real.exp_zero,one_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun m => (budget K)^m/(m.factorial:ℝ)) fun m _ => ?_).trans ?_)
    · rw [norm_div,norm_pow,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity)
    · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum]
      simp only [smul_eq_mul, mul_comm ((↑(Nat.factorial _):ℝ)⁻¹), ← div_eq_mul_inv]
      exact (NormedSpace.expSeries_div_summable ℝ (budget K)).sum_le_tsum _
        (fun _ _ => by
          have h : 0 ≤ budget K := (norm_nonneg _).trans hB
          positivity)
  · filter_upwards with θ
    have h := (NormedSpace.expSeries_div_hasSum_exp (𝕂:=ℂ) (energy K (fun i => (θ i:ℂ)))).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at h
    unfold numeratorTaylor numerator boltzmann
    rw [← char_pair]
    exact h.const_mul _

theorem actual_ferromagnetic_correlation_nonneg {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n)
    (hK : ∀ p ∈ bonds n, 0 ≤ K p.1 p.2) : 0 ≤ cosCorrelation K x y := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (numerator_taylor_tendsto K x y)
  have hnon : 0 ≤ (∫ θ, numerator K x y (fun i => (θ i:ℂ)) ∂angleProduct n).re :=
    ge_of_tendsto (x := (atTop : Filter ℕ)) h (Eventually.of_forall fun L =>
      (numeratorTaylor_fourier K x y L hK).integral_re_nonneg)
  rw [cosCorrelation_eq_re,correlation,partition_eq_real,Complex.div_ofReal_re]
  exact div_nonneg hnon (realPartition_pos K).le

#print axioms actual_ferromagnetic_correlation_nonneg
end MarginalXY
