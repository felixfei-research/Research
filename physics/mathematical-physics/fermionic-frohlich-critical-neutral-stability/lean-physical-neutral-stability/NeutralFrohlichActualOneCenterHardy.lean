import NeutralFrohlichActualRegularizedHardy
import Mathlib.Analysis.SpecificLimits.Basic

/-! Monotone regularization limit proves the actual one-centre Hardy
inequality with constant 4 in physical three-dimensional Lebesgue
space for C¹ compactly supported Hilbert-valued probes. The anchor
itself has Lean's inverse-zero convention; no nonintegrable values
are silently used in Bochner integration. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def hardyRegularizer (n : ℕ) : ℝ := ((n+1 : ℕ):ℝ)⁻¹

theorem hardyRegularizer_pos (n : ℕ) : 0<hardyRegularizer n := by
  unfold hardyRegularizer
  positivity

theorem hardyRegularizer_anti : Antitone hardyRegularizer := by
  intro i j hij
  unfold hardyRegularizer
  simpa only [one_div] using one_div_le_one_div_of_le
    (show 0<((i+1 : ℕ):ℝ) by positivity) (show ((i+1 : ℕ):ℝ)≤((j+1 : ℕ):ℝ) by exact_mod_cast Nat.add_le_add_right hij 1)

theorem hardyRegularizer_tendsto : Tendsto hardyRegularizer atTop (𝓝 0) :=
  tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

theorem actual_oneCenterHardy_four : OneCenterHardy E 4 := by
  intro a u hu hc
  let ρ := physicalMassDensity u
  let F := fun n : ℕ => fun x : PhysSpace => ENNReal.ofReal (regularizedInverse (hardyRegularizer n) a x*ρ x)
  let G := fun x : PhysSpace => (dist x a)⁻¹^2*ρ x
  let T := ∫ x,physicalKineticDensity u x
  have hT : 0≤T := integral_nonneg (fun x => sq_nonneg _)
  have hGnon : ∀ x,0≤G x := by
    intro x
    dsimp [G,ρ,physicalMassDensity]
    positivity
  have hGmeas : Measurable G := by
    unfold G ρ physicalMassDensity
    exact (by fun_prop : Measurable (fun x : PhysSpace => (dist x a)⁻¹^2)).mul (hu.continuous.norm.pow 2).measurable
  have hFmeas (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp (((regularizedInverse_contDiff _ (hardyRegularizer_pos n) a).continuous.mul
      (hu.continuous.norm.pow 2)).measurable)
  have hFmono : Monotone F := by
    intro i j hij x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (‖u x‖))
    unfold regularizedInverse
    simpa only [one_div] using one_div_le_one_div_of_le
      (add_pos_of_pos_of_nonneg (hardyRegularizer_pos j) (sq_nonneg ‖x-a‖))
      (add_le_add_right (hardyRegularizer_anti hij) _)
  have hFbound (n : ℕ) : (∫⁻ x,F n x) ≤ ENNReal.ofReal (4*T) := by
    have h := actual_regularized_Hardy_bound _ (hardyRegularizer_pos n) a u hu hc
    rw [show (∫⁻ x,F n x) = ∫⁻ x,ENNReal.ofReal (regularizedInverse (hardyRegularizer n) a x*ρ x) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal h.1]
    · exact ENNReal.ofReal_le_ofReal h.2
    · exact Eventually.of_forall fun x => mul_nonneg (regularizedInverse_pos _ (hardyRegularizer_pos n) a x).le (sq_nonneg _)
  have hPt (x : PhysSpace) : ENNReal.ofReal (G x) ≤ ⨆ n,F n x := by
    by_cases hx : x=a
    · simp [G,hx]
    · have hden : ‖x-a‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
      have hd : Tendsto (fun n : ℕ => hardyRegularizer n+‖x-a‖^2) atTop (𝓝 (‖x-a‖^2)) := by
        simpa only [zero_add] using hardyRegularizer_tendsto.add_const (‖x-a‖^2)
      have hinv := hd.inv₀ hden
      have hreal := hinv.mul_const (ρ x)
      have he : Tendsto (fun n : ℕ => F n x) atTop (𝓝 (ENNReal.ofReal (G x))) := by
        have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
        simpa only [F,G,regularizedInverse,dist_eq_norm,inv_pow] using hh
      exact le_of_tendsto he (Eventually.of_forall fun n => le_iSup (fun n => F n x) n)
  have hInt : (∫⁻ x,ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (4*T) := calc
    _ ≤ ∫⁻ x,⨆ n,F n x := lintegral_mono hPt
    _ = ⨆ n,∫⁻ x,F n x := lintegral_iSup hFmeas hFmono
    _ ≤ _ := iSup_le hFbound
  have hg : Integrable G volume := (lintegral_ofReal_ne_top_iff_integrable
    hGmeas.aestronglyMeasurable (Eventually.of_forall hGnon)).1
      ((hInt.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hg,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hGnon)] at hInt
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤4*T)).mp hInt

/-- The physical smooth compactly supported conditional probe inequality
now derives one-centre Hardy, nearest-anchor cutoff and the cap itself.
The usual spin-resolved LT kinetic inequality remains the separate
analytic input, and T dominates the actual operator-norm kinetic. -/
theorem physical_conditional_probe_from_LT {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (K q b T : ℝ)
    (hK : 0<K) (hq : 0<q) (hb : 0≤b) (hbSmall : b≤1/64)
    (hT : (∫ x,physicalKineticDensity u x) ≤ T)
    (hLT : (K/q^(2/3:ℝ))*(∫ x,physicalMassDensity u x^(5/3:ℝ)) ≤ T) :
    b*(∫ x,nearestAnchorWeight a x*physicalMassDensity u x) -
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*
       (∑ i,(nearestSeparation a i)⁻¹^2) ≤ T := by
  convert physical_conditional_probe_from_oneCenter_and_LT a ha u hu hc 4 K q b T
    (by norm_num) hK hq hb (by norm_num;exact hbSmall) actual_oneCenterHardy_four hT hLT using 2
  norm_num

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.hardyRegularizer_anti
#print axioms NeutralFrohlichGram.hardyRegularizer_tendsto
#print axioms NeutralFrohlichGram.actual_oneCenterHardy_four
#print axioms NeutralFrohlichGram.physical_conditional_probe_from_LT
