import CaflischScalarPalmBessel
import CaflischScalarShellGeometry
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace CaflischScalar

variable {ι Ω Ψ Ξ : Type*} [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace Ξ]

def bothWeight (A₀ : Ω→Bool) (A : Ω→ι→Bool) (ω : Ω) (j : ι) : ℝ :=
  activeWeight (A₀ ω)*activeWeight (A ω j)

lemma bothWeight_nonneg (A₀ : Ω→Bool) (A : Ω→ι→Bool) (ω : Ω) (j : ι) :
    0≤bothWeight A₀ A ω j := by unfold bothWeight activeWeight; split <;> split <;> norm_num

lemma bothWeight_sq (A₀ : Ω→Bool) (A : Ω→ι→Bool) (ω : Ω) (j : ι) :
    (bothWeight A₀ A ω j)^2=bothWeight A₀ A ω j := by
  unfold bothWeight activeWeight; split <;> split <;> norm_num

noncomputable def meanInfluence (μ : Measure Ω) (ν : Measure Ψ) {p : ℝ}
    (A₀ : Ω→Bool) (A : Ω→ι→Bool)
    (L : Ω→ConditionalMarkLaw ν p ι) (Y : Ω→Ψ→ℝ) (j : ι) :=
  ∫ ω, bothWeight A₀ A ω j * BranchDifference ν (L ω) (Y ω) j ∂μ

noncomputable def squareInfluence (μ : Measure Ω) (ν : Measure Ψ) {p : ℝ}
    (A₀ : Ω→Bool) (A : Ω→ι→Bool)
    (L : Ω→ConditionalMarkLaw ν p ι) (Y : Ω→Ψ→ℝ) (j : ι) :=
  ∫ ω, bothWeight A₀ A ω j * (BranchDifference ν (L ω) (Y ω) j)^2 ∂μ

noncomputable def actualToggle (ν : Measure Ψ) {p : ℝ}
    (A₀ : Ω→Bool) (A : Ω→ι→Bool)
    (L : Ω→ConditionalMarkLaw ν p ι) (Y : Ω→Ψ→ℝ) (j : ι) (z : Ω×Ψ) :=
  bothWeight A₀ A z.1 j * branchInfluence (L z.1) (Y z.1) j z.2

/-- The literal Eq. (16) branch change after merely imposing the observer
coin (b_0=1), with the two active factors evaluated on the exposed background. -/
theorem actual_common_environment_mean {μ : Measure Ω} [SFinite μ] {ν : Measure Ψ} [SFinite ν] {p : ℝ}
    (A₀ : Ω→Bool) (A : Ω→ι→Bool) (L : Ω→ConditionalMarkLaw ν p ι) (Y : Ω→Ψ→ℝ)
    (j : ι)
    (hI : Integrable (actualToggle ν A₀ A L Y j) (μ.prod ν))
    (hInt : ∀ ω, Integrable (branchInfluence (L ω) (Y ω) j) ν)
    (h0 : ∀ ω, Integrable (fun z=>Y ω ((L ω).setBit j false z)) ν)
    (h1 : ∀ ω, Integrable (fun z=>Y ω ((L ω).setBit j true z)) ν) :
    (∫ z, actualToggle ν A₀ A L Y j z ∂μ.prod ν) = p*meanInfluence μ ν A₀ A L Y j := by
  rw [integral_prod _ hI]
  unfold meanInfluence
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  change (∫ z, bothWeight A₀ A ω j*branchInfluence (L ω) (Y ω) j z ∂ν) = _
  rw [integral_const_mul,actual_presence_difference (L ω) (Y ω) j (hInt ω) (h0 ω) (h1 ω),mul_left_comm]

theorem scalar_shell_actual_Cauchy {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ψ}
    {p : ℝ} (A₀ : Ω→Bool) (A : Ω→ι→Bool)
    (L : Ω→ConditionalMarkLaw ν p ι) (Y : Ω→Ψ→ℝ) (J : Finset ι)
    (hMean : ∀ j∈J, Integrable (fun ω=>bothWeight A₀ A ω j*BranchDifference ν (L ω) (Y ω) j) μ)
    (hSq : ∀ j∈J, Integrable (fun ω=>bothWeight A₀ A ω j*(BranchDifference ν (L ω) (Y ω) j)^2) μ) :
    (∑ j∈J, meanInfluence μ ν A₀ A L Y j)^2≤
      (J.card:ℝ)*(∑ j∈J, squareInfluence μ ν A₀ A L Y j) := by
  have h (j : ι) (hj : j∈J) : (meanInfluence μ ν A₀ A L Y j)^2≤squareInfluence μ ν A₀ A L Y j := by
    unfold meanInfluence squareInfluence
    refine (CaflischStokes.square_of_mean_bound μ _ (hMean j hj) ?_).trans_eq ?_
    · simpa only [mul_pow,bothWeight_sq] using hSq j hj
    · simp only [mul_pow,bothWeight_sq]
  have hc : (∑ j∈J,meanInfluence μ ν A₀ A L Y j)^2 ≤
      (J.card:ℝ)*(∑ j∈J,(meanInfluence μ ν A₀ A L Y j)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) J (fun _=>1) (meanInfluence μ ν A₀ A L Y)
  refine hc.trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

theorem scalar_masked_palm_bessel
    (μ : Measure Ω) (ν : Measure Ψ) [IsProbabilityMeasure ν]
    (palm : Measure Ξ) [IsProbabilityMeasure palm] (U : Ξ→ℝ)
    (p θ volumeCell : ℝ) (hp : 0 < p) (hp1 : p<1)
    (A₀ : Ω→Bool) (A : Ω→ι→Bool)
    (L : Ω→ConditionalMarkLaw ν p ι) (Y : Ω→Ψ→ℝ) (J : Finset ι)
    (hY : ∀ ω,MemLp (Y ω) 2 ν) (hC : ∀ ω j,MemLp (NormCoin ν (L ω) j) 2 ν)
    (hYInt : Integrable (fun ω=>activeWeight (A₀ ω)*(∫ z,(Y ω z)^2 ∂ν)) μ)
    (hD : ∀ j, Integrable (fun ω=>activeWeight (A₀ ω)*(BranchDifference ν (L ω) (Y ω) j)^2) μ)
    (hDSq : ∀ j, Integrable (fun ω=>bothWeight A₀ A ω j*(BranchDifference ν (L ω) (Y ω) j)^2) μ)
    (hCampbell : p*(∫ ω,activeWeight (A₀ ω)*(∫ z,(Y ω z)^2 ∂ν) ∂μ)
      ≤ θ*volumeCell*variance U palm) :
    p^2*(1-p)*(∑ j∈J,squareInfluence μ ν A₀ A L Y j) ≤ θ*volumeCell*variance U palm := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj=>?_))
    (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp1.le))).trans
    (scalar_palm_bessel μ ν palm U p θ volumeCell hp hp1 L A₀ Y J hY hC hYInt hD hCampbell)
  unfold squareInfluence
  apply integral_mono (hDSq j) (hD j)
  intro ω
  cases hA : A₀ ω <;> cases hB : A ω j <;> simp [bothWeight,activeWeight,hA,hB,sq_nonneg]

end CaflischScalar
