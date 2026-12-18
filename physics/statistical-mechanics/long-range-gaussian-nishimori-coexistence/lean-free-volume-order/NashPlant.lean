import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace NishimoriOrder
open Finset ProbabilityTheory MeasureTheory Function
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev Spin (V : Type*) := V → Bool

def sign (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem sign_sq (b : Bool) : (sign b)^2=1 := by cases b <;> norm_num [sign]
@[simp] theorem sign_abs (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]

def signMul (a b : Bool) := a == b

@[simp] theorem sign_signMul (a b : Bool) : sign (signMul a b)=sign a*sign b := by
  cases a <;> cases b <;> norm_num [sign,signMul]

@[simp] theorem signMul_left_invol (a b : Bool) : signMul a (signMul a b)=b := by
  cases a <;> cases b <;> rfl

def gauge (x : Spin V) : Spin V ≃ Spin V where
  toFun s i := signMul (x i) (s i)
  invFun s i := signMul (x i) (s i)
  left_inv s := funext fun _ => signMul_left_invol _ _
  right_inv s := funext fun _ => signMul_left_invol _ _

def pair (s : Spin V) (i j : V) := sign (s i)*sign (s j)

theorem pair_sq (s : Spin V) (i j : V) : (pair s i j)^2=1 := by
  unfold pair
  rw [mul_pow,sign_sq,sign_sq,mul_one]

theorem pair_abs (s : Spin V) (i j : V) : |pair s i j|=1 := by
  unfold pair
  rw [abs_mul,sign_abs,sign_abs,mul_one]

theorem pair_gauge (x s : Spin V) (i j : V) :
    pair (gauge x s) i j = pair x i j * pair s i j := by
  unfold gauge pair
  simp only [Equiv.coe_fn_mk,sign_signMul]
  ring

variable (L R : E → V)

def observationsGauge (x : Spin V) (y : E → ℝ) (e : E) := pair x (L e) (R e)*y e

def energy (m y : E → ℝ) (s : Spin V) :=
  ∑ e, m e*y e*pair s (L e) (R e)

def weight (m y : E → ℝ) (s : Spin V) := Real.exp (energy L R m y s)

def normalizer (m y : E → ℝ) : ℝ := ∑ s : Spin V, weight L R m y s

theorem normalizer_pos (m y : E → ℝ) : 0<normalizer L R m y :=
  Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty

def gibbsPair (m y : E → ℝ) (i j : V) : ℝ :=
  (∑ s : Spin V, weight L R m y s * pair s i j) / normalizer L R m y

def likelihood (m y : E → ℝ) (s : Spin V) :=
  ∏ e, gaussianPDFReal (m e*pair s (L e) (R e)) 1 (y e)

def baselineDensity (m y : E → ℝ) :=
  ∏ e, gaussianPDFReal 0 1 (y e)*Real.exp (-((m e)^2)/2)

theorem gaussian_edge_factor (m y a : ℝ) (ha : a^2=1) :
    gaussianPDFReal (m*a) 1 y =
      (gaussianPDFReal 0 1 y*Real.exp (-m^2/2))*Real.exp (m*y*a) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 1
  ring_nf
  rw [ha]
  ring

theorem likelihood_factor (m y : E → ℝ) (s : Spin V) :
    likelihood L R m y s = baselineDensity m y*weight L R m y s := by
  unfold likelihood baselineDensity weight energy
  simp_rw [gaussian_edge_factor _ _ _ (pair_sq s _ _)]
  rw [Finset.prod_mul_distrib,Real.exp_sum]

theorem baselineDensity_pos (m y : E → ℝ) : 0 < baselineDensity m y := by
  unfold baselineDensity
  exact Finset.prod_pos fun e _ => mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (Real.exp_pos _)

def obsDensity (m y : E → ℝ) : ℝ :=
  (∑ s : Spin V, likelihood L R m y s) / (Fintype.card (Spin V) : ℝ)

theorem obsDensity_pos (m y : E → ℝ) : 0<obsDensity L R m y := by
  have hC : 0 < (Fintype.card (Spin V):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply div_pos _ hC
  simp_rw [likelihood_factor]
  rw [← Finset.mul_sum]
  exact mul_pos (baselineDensity_pos m y) (normalizer_pos L R m y)

theorem density_posterior_pair (m y : E → ℝ) (i j : V) :
    (∑ s : Spin V, likelihood L R m y s * pair s i j)/(Fintype.card (Spin V):ℝ) =
      obsDensity L R m y * gibbsPair L R m y i j := by
  unfold obsDensity gibbsPair
  simp_rw [likelihood_factor, mul_assoc (baselineDensity m y)]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  change baselineDensity m y * (∑ s : Spin V,weight L R m y s*pair s i j) / (Fintype.card (Spin V):ℝ) =
    baselineDensity m y * normalizer L R m y / (Fintype.card (Spin V):ℝ) *
      ((∑ s : Spin V,weight L R m y s * pair s i j) / normalizer L R m y)
  field_simp [(normalizer_pos L R m y).ne']
  <;> ring

theorem energy_gauge (m y : E → ℝ) (x s : Spin V) :
    energy L R m y (gauge x s) = energy L R m (observationsGauge L R x y) s := by
  unfold energy observationsGauge
  apply Finset.sum_congr rfl
  intro e _
  rw [pair_gauge]
  ring

theorem normalizer_gauge (m y : E → ℝ) (x : Spin V) :
    normalizer L R m y = normalizer L R m (observationsGauge L R x y) := by
  unfold normalizer weight
  rw [← Equiv.sum_comp (gauge x) (fun s => Real.exp (energy L R m y s))]
  simp_rw [energy_gauge]

theorem gibbsPair_gauge (m y : E → ℝ) (x : Spin V) (i j : V) :
    pair x i j * gibbsPair L R m y i j =
      gibbsPair L R m (observationsGauge L R x y) i j := by
  unfold gibbsPair
  rw [← Equiv.sum_comp (gauge x) (fun s => weight L R m y s * pair s i j),normalizer_gauge L R m y x]
  simp_rw [pair_gauge]
  unfold weight
  simp_rw [energy_gauge]
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun q : ℝ => q / normalizer L R m (observationsGauge L R x y))
  apply Finset.sum_congr rfl
  intro s _
  have Q := pair_sq x i j
  linear_combination Real.exp (energy L R m (observationsGauge L R x y) s) * pair s i j * Q

#print axioms density_posterior_pair
#print axioms gibbsPair_gauge
