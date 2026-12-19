import MakPWIT
import MakUniformPrior
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace MakWindow

theorem mean_one_exponential : (∫ x : ℝ, x ∂expMeasure (1:ℝ)) = 1 := by
  let p : ℝ→ℝ≥0 := fun x => Real.toNNReal (gammaPDFReal 1 1 x)
  have hp : Measurable p := (measurable_gammaPDFReal 1 1).real_toNNReal
  have hp' : ∀ x, (p x:ℝ) = gammaPDFReal 1 1 x :=
    fun x => Real.coe_toNNReal _ (gammaPDFReal_nonneg (by norm_num) (by norm_num) _)
  change (∫ x : ℝ, x ∂volume.withDensity (fun y => (p y : ℝ≥0∞))) = 1
  rw [integral_withDensity_eq_integral_smul hp]
  have he (x : ℝ) : p x • x = (Set.Ici 0).indicator (fun z => z*Real.exp (-z)) x := by
    change (p x:ℝ)*x = _
    rw [hp' x]
    by_cases h : 0≤x <;> simp [gammaPDFReal,Set.indicator,h,mul_comm]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  have hf := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2:ℝ)) (r := (1:ℝ))
      (by norm_num) (by norm_num)
  norm_num [show Real.Gamma 2 = 1 from by
    simpa using (Real.Gamma_nat_eq_factorial 1)] at hf
  exact hf

theorem exponential_integrable : Integrable (fun x : ℝ => x) (expMeasure (1:ℝ)) := by
  by_contra h
  have hz := integral_undef h
  rw [mean_one_exponential] at hz
  norm_num at hz

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Strong law on all vertices of the actual Ulam–Harris tree with independent
mean-one exponential holding times. In particular every vertex has finite
total Boltzmann conductance almost surely, for every fixed b>0. -/
theorem pwit_iid_boltzmann (G : PWEdge→Ω→ℝ)
    (hm : ∀ e, Measurable (G e)) (hI : iIndepFun G μ)
    (hl : ∀ e, Measure.map (G e) μ = expMeasure (1:ℝ)) {b : ℝ} (hb : 0<b) :
    ∀ᵐ ω ∂μ, ∀ v : PWVertex, Summable (fun k => Real.exp (-b * pwCost
      (fun a j => G (a,j) ω) (v,k))) := by
  rw [ae_all_iff]
  intro v
  let X : ℕ→Ω→ℝ := fun k => G (v,k)
  have hX (k) : Measurable (X k) := hm _
  have hId (k) : IdentDistrib (X k) (X 0) μ μ :=
    ⟨(hX k).aemeasurable,(hX 0).aemeasurable,(hl _).trans (hl _).symm⟩
  have hIn : iIndepFun X μ :=
    hI.precomp (g := fun k : ℕ => (v,k)) (fun _ _ h => congrArg Prod.snd h)
  have hJ : Integrable (X 0) μ := by
    have hh : Integrable (fun x : ℝ => x) (Measure.map (X 0) μ) := by
      rw [hl]; exact exponential_integrable
    exact hh.comp_aemeasurable (hX 0).aemeasurable
  have hM : (∫ ω,X 0 ω ∂μ) = 1 := by
    rw [← integral_map (hX 0).aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id,hl,mean_one_exponential]
  have h := strong_law_ae_real X hJ (fun _ _ hne => hIn.indepFun hne) hId
  filter_upwards [h] with ω hω
  exact pw_cost_exp_summable (fun a j => G (a,j) ω) b hb v (by simpa [hM,X] using hω)
end MakWindow
