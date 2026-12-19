import CaflischScalarIdentities
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace CaflischScalar
variable {ι Ω Ψ Ξ : Type*} [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace Ξ]

def activeWeight (b : Bool) : ℝ := if b then 1 else 0

/-- Exact Campbell/observer test integrated over the raw background.
The observer-active factor remains outside the conditional row. -/
theorem scalar_palm_bessel
    (μ : Measure Ω) (ν : Measure Ψ) [IsProbabilityMeasure ν]
    (palm : Measure Ξ) [IsProbabilityMeasure palm] (U : Ξ→ℝ)
    (p θ volumeCell : ℝ) (hp : 0<p) (hp1 : p<1)
    (L : Ω→ConditionalMarkLaw ν p ι) (obsActive : Ω→Bool) (Y : Ω→Ψ→ℝ) (J : Finset ι)
    (hY : ∀ ω,MemLp (Y ω) 2 ν) (hC : ∀ ω j,MemLp (NormCoin ν (L ω) j) 2 ν)
    (hYInt : Integrable (fun ω=>activeWeight (obsActive ω)*(∫ z,(Y ω z)^2 ∂ν)) μ)
    (hD : ∀ j, Integrable (fun ω=>activeWeight (obsActive ω)*(BranchDifference ν (L ω) (Y ω) j)^2) μ)
    (hCampbell : p*(∫ ω,activeWeight (obsActive ω)*(∫ z,(Y ω z)^2 ∂ν) ∂μ)
      ≤ θ*volumeCell*variance U palm) :
    p^2*(1-p)*(∑ j∈J,∫ ω,activeWeight (obsActive ω)*(BranchDifference ν (L ω) (Y ω) j)^2 ∂μ)
      ≤ θ*volumeCell*variance U palm := by
  have hpos : 0<p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  have h (ω : Ω) := actual_conditional_bessel hpos (L ω) (hY ω) (hC ω) J
  have hbound : (p*(1-p))*(∑ j∈J,∫ ω,activeWeight (obsActive ω)*
      (BranchDifference ν (L ω) (Y ω) j)^2 ∂μ) ≤
        ∫ ω,activeWeight (obsActive ω)*(∫ z,(Y ω z)^2 ∂ν) ∂μ := by
    have hInt := (integrable_finset_sum J fun j _=>hD j).const_mul (p*(1-p))
    rw [←integral_finset_sum _ (fun j _=>hD j),←integral_const_mul]
    apply integral_mono hInt hYInt
    intro ω
    have hweight : 0≤activeWeight (obsActive ω) := by unfold activeWeight; split <;> norm_num
    have hh := mul_le_mul_of_nonneg_left (h ω) hweight
    rw [←mul_assoc,mul_comm (activeWeight (obsActive ω)),mul_assoc,mul_sum] at hh
    exact hh
  have hh := mul_le_mul_of_nonneg_left hbound hp.le
  have hnorm : p*(p*(1-p)) = p^2*(1-p) := by ring
  rw [←mul_assoc,hnorm] at hh
  exact hh.trans hCampbell

end CaflischScalar
