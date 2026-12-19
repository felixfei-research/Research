import NonMongeObservable
import NonMongeLowerMetric
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NonMongeCoulomb

abbrev Cartesian := Fin 3 × Fin 3

def amplitudeDensity {Spin : Type*} [Fintype Spin] (ψ : Spin → Config → ℂ) (q : Config) :=
  ∑ σ, ‖ψ σ q‖^2

def waveLaw {Spin : Type*} [Fintype Spin] (ψ : Spin → Config → ℂ) : Measure Config :=
  volume.withDensity (fun q => ENNReal.ofReal (amplitudeDensity ψ q))

def gradientDensity {Spin : Type*} [Fintype Spin] (Dψ : Spin → Cartesian → Config → ℂ) (q : Config) :=
  ∑ a, ∑ σ, ‖Dψ σ a q‖^2

def fieldNormSq (W : Cartesian → Config → ℝ) (q : Config) :=
  ∑ a, (W a q)^2

def fieldCross {Spin : Type*} [Fintype Spin] (ψ : Spin → Config → ℂ)
    (Dψ : Spin → Cartesian → Config → ℂ) (W : Cartesian → Config → ℝ) (q : Config) :=
  ∑ a, ∑ σ, W a q * ((star (ψ σ q))*(Dψ σ a q)).re

lemma physical_wave_square {Spin : Type*} [Fintype Spin] (ψ : Spin → Config → ℂ)
    (Dψ : Spin → Cartesian → Config → ℂ) (W : Cartesian → Config → ℝ)
    (h : ℝ) (q : Config) :
    0 ≤ h^4*gradientDensity Dψ q + fieldNormSq W q * amplitudeDensity ψ q +
      2*h^2*fieldCross ψ Dψ W q := by
  have hs : 0 ≤ ∑ a : Cartesian, ∑ σ : Spin,
      (h^4*‖Dψ σ a q‖^2+(W a q)^2*‖ψ σ q‖^2+2*h^2*(W a q*((star (ψ σ q))*Dψ σ a q).re)) := by
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro σ _
    have hh := complex_component_square (Dψ σ a q) (ψ σ q) (h^2) (W a q)
    convert hh using 1 <;> ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
  unfold gradientDensity fieldNormSq amplitudeDensity fieldCross
  simpa only [← Finset.mul_sum] using hs

lemma waveLaw_expectation {Spin : Type*} [Fintype Spin] (ψ : Spin → Config → ℂ)
    (hm : Measurable (amplitudeDensity ψ)) (f : Config → ℝ) :
    (∫ q, f q ∂waveLaw ψ) = ∫ q, f q * amplitudeDensity ψ q := by
  have hp q : 0≤amplitudeDensity ψ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmeas : Measurable (fun q => ENNReal.ofReal (amplitudeDensity ψ q)) := hm.ennreal_ofReal
  rw [waveLaw, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  congr 1
  funext q
  simp [ENNReal.toReal_ofReal (hp q),smul_eq_mul,mul_comm]

theorem slack_energy_square {Spin : Type*} [Fintype Spin] (ψ : Spin → Config → ℂ)
    (Dψ : Spin → Cartesian → Config → ℂ) (W : Cartesian → Config → ℝ)
    (V divW : Config → ℝ) (h : ℝ)
    (hψ : Measurable (amplitudeDensity ψ))
    (hgrad : Integrable (gradientDensity Dψ) volume)
    (hcross : Integrable (fieldCross ψ Dψ W) volume)
    (hWind : Integrable (fun q => fieldNormSq W q * amplitudeDensity ψ q) volume)
    (hV : Integrable (fun q => V q * amplitudeDensity ψ q) volume)
    (hbound : ∀ᵐ q ∂volume,
      fieldNormSq W q * amplitudeDensity ψ q ≤ 2*V q*amplitudeDensity ψ q)
    (hIBP : ∫ q, fieldCross ψ Dψ W q = -(∫ q, divW q ∂waveLaw ψ)/2) :
    h^2/2*(∫ q, divW q ∂waveLaw ψ) ≤
      (∫ q, V q ∂waveLaw ψ) + h^4/2*(∫ q, gradientDensity Dψ q) := by
  have h0 : 0 ≤ ∫ q, h^4*gradientDensity Dψ q + fieldNormSq W q*amplitudeDensity ψ q +
      (2*h^2)*fieldCross ψ Dψ W q := integral_nonneg (physical_wave_square ψ Dψ W h)
  rw [integral_add (f:=fun q => h^4*gradientDensity Dψ q + fieldNormSq W q*amplitudeDensity ψ q)
      (g:=fun q => (2*h^2)*fieldCross ψ Dψ W q) ((hgrad.const_mul _).add hWind) (hcross.const_mul _),
    integral_add (f:=fun q=>h^4*gradientDensity Dψ q) (g:=fun q=>fieldNormSq W q*amplitudeDensity ψ q)
      (hgrad.const_mul _) hWind, integral_const_mul, integral_const_mul, hIBP] at h0
  have h1 := integral_mono_ae hWind (hV.const_mul 2)
    (hbound.mono (fun q hq => by simpa [mul_assoc] using hq))
  rw [integral_const_mul, ←waveLaw_expectation ψ hψ V] at h1
  nlinarith only [h0,h1]

end NonMongeCoulomb
