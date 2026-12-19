import LifshitzActualEnergyPoisson
import Mathlib.Probability.Distributions.Poisson
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

lemma poisson_pmf_laplace (r : ℝ≥0) (t : ℝ) :
    (∑' k : ℕ, Real.exp (-t*k)*poissonPMFReal r k)=
      Real.exp (-((1-Real.exp (-t))*(r:ℝ))) := by
  unfold poissonPMFReal
  simp_rw [mul_comm (-t),Real.exp_nat_mul]
  have he (k : ℕ) : (Real.exp (-t))^k*(Real.exp (-(r:ℝ))*(r:ℝ)^k/↑k.factorial)=
      Real.exp (-(r:ℝ))*((Real.exp (-t)*(r:ℝ))^k/↑k.factorial) := by rw [mul_pow]; ring
  simp_rw [he]
  rw [tsum_mul_left,←congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) (Real.exp (-t)*(r:ℝ)),←Real.exp_eq_exp_ℝ,←Real.exp_add]
  congr 1; ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Observable characterization of the intensity-one energy Poisson limit:
simultaneous count Laplace transforms, boundary-at-zero control, and
absence of repeated physical eigenvalues on every bounded unfolded range.
The all-spectrum sum includes multiplicity and uses the unmodified IDS. -/
def EnergyPoissonLaw (μ : Measure Ω) (N : ℝ→ℝ) (V : ℕ→ℝ) (E : ℕ→Ω→ℕ→ℝ) : Prop :=
  (∀ (κ : Type) (J : Finset κ) (a b t : κ→ℝ),
    (∀ j∈J,0<a j) → (∀ j∈J,a j≤b j) → (∀ j∈J,0≤t j) →
    J.toSet.PairwiseDisjoint (fun j=>Ioc (a j) (b j)) →
    Tendsto (fun n=>∫ ω,Real.exp (-(∑' j,intervalTest J a b t (unfolded N (V n) (E n ω j)))) ∂μ)
      atTop (𝓝 (Real.exp (-(∑ j∈J,(1-Real.exp (-t j))*(b j-a j)))))) ∧
  (∀ eps>0,∃ y>0,∀ᶠ n in atTop,μ.real {ω | ∃ j,unfolded N (V n) (E n ω j)≤y}<eps) ∧
  (∀ y : ℝ,Tendsto (fun n=>μ.real {ω | ∃ j,unfolded N (V n) (E n ω j)≤y ∧
    ∃ i,i≠j ∧ E n ω i=E n ω j}) atTop (𝓝 0))

set_option maxHeartbeats 650000 in
theorem actual_lifshitz_partV_unfolded_energy_poisson {ι : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ) (shifted E : ℕ→Ω→ℕ→ℝ)
    (src : ℕ→Ω→ℕ→ι) (G : ℕ→Set Ω)
    (hG : ∀ n,MeasurableSet (G n))
    (hGprob : Tendsto (fun n=>μ.real (G n)ᶜ) atTop (𝓝 0))
    (F₁ F₂ η σ δ : ℕ→ℝ)
    (hGood : ∀ n,∀ ω∈G n, GoodOrderedSpectrum (B n) (fun p=>m n p ω)
      (shifted n ω) (E n ω) (F₁ n) (F₂ n) (η n) (σ n) (src n ω))
    (N : ℝ→ℝ) (V : ℕ→ℝ) (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hC : Tendsto (fun n=>unfolded N (V n) (F₁ n)) atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hMod : ∀ n,∀ e≤F₁ n,V n*(N (e+2*σ n)-N (e-2*σ n))≤δ n)
    (hE : ∀ n j,Measurable (fun ω=>E n ω j))
    (hLocal : ∀ n ω y, {j | unfolded N (V n) (E n ω j)≤y}.Finite)
    (hm : ∀ n i,Measurable (m n i)) (hIndep : ∀ n,iIndepFun (m n) μ)
    (hQ : ∀ y>0,Tendsto (fun n=>unfolded N (V n) (physicalQuantile N (V n) y)) atTop (𝓝 y))
    (hB : ∀ y>0,Tendsto (fun n=>∑ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y))
      atTop (𝓝 y))
    (hMax : ∀ y>0, ∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤η n ∧ ∀ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y)≤η n) :
    EnergyPoissonLaw μ N V E := by
  have hInt (x : ℝ) (hx : 0<x) :=
    physical_block_intensity μ B m N hN V hV 1 zero_le_one hQ (fun y hy=>by simpa using hB y hy) hx
  simp only [mul_one] at hInt
  refine ⟨?_,no_true_unfolded_mass_lost_at_zero μ B m shifted E src G hGprob F₁ F₂ η σ δ
    hGood N V hN hV hC hδ hMod hInt,
    actual_simplicity_with_probability_tending_one μ B m shifted E src G hGprob F₁ F₂ η σ hGood N V hN hV hC⟩
  intro κ J a b t ha hab ht hd
  let L := Real.exp (-(∑ j∈J,(1-Real.exp (-t j))*(b j-a j)))
  let full := fun n=>∫ ω,Real.exp (-(∑' j,intervalTest J a b t (unfolded N (V n) (E n ω j)))) ∂μ
  let trunc := fun n=>∫ ω,Real.exp (-(∑ j∈Finset.range (B n).card,
    intervalTest J a b t (unfolded N (V n) (E n ω j)))) ∂μ
  let block := fun n=>∫ ω,Real.exp (-(∑ p∈B n,intervalTest J a b t (unfolded N (V n) (m n p ω)))) ∂μ
  have hFull : Tendsto (fun n=>|full n-trunc n|) atTop (𝓝 0) :=
    full_energy_laplace_no_truncation μ B m shifted E src G hG hGprob F₁ F₂ η σ hGood N V hN hV hC hE hLocal J a b t ht
  have hTrunc : Tendsto (fun n=>|trunc n-block n|) atTop (𝓝 0) :=
    actual_energy_laplace_transfer μ B m shifted E src G hG hGprob F₁ F₂ η σ δ hGood N V hN hV hC hδ hMod hm hE
      hInt J a b t ha hab ht
  have hb : Tendsto block atTop (𝓝 L) :=
    physical_block_interval_laplace μ B m hm hIndep N hN V hV hQ hB hMax J a b t ha hab ht hd
  have hDif : Tendsto (fun n=>|full n-block n|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun n=>abs_sub_le _ _ _)
    simpa using hFull.add hTrunc
  have h0 : Tendsto (fun n=>full n-block n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hDif)
  change Tendsto full atTop (𝓝 L)
  simpa only [zero_add,sub_add_cancel] using h0.add hb

end LifshitzEnergy
