import GibbsJointMarginal
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory
namespace GibbsFit.Binary
local notation "Cp" => CompactlySupportedContinuousMap SpinPair ℝ

noncomputable def siteMismatch (j : ℤ) (x : SpinPair) : ℝ := if x.1 j≠x.2 j then 1 else 0
theorem siteMismatch_cont (j : ℤ) : Continuous (siteMismatch j) := by
  have hc : Continuous (fun z : SpinPair => (z.1 j,z.2 j)) :=
    ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
  exact (continuous_of_discreteTopology : Continuous (fun y : Bool×Bool =>
    if y.1 ≠ y.2 then (1:ℝ) else 0)).comp hc
theorem siteMismatch_nonneg (j : ℤ) (x : SpinPair) : 0≤siteMismatch j x := by
  unfold siteMismatch
  split <;> norm_num
theorem siteMismatch_le_one (j : ℤ) (x : SpinPair) : siteMismatch j x≤1 := by
  unfold siteMismatch
  split <;> norm_num

theorem weightedDisagreement_update_eq (j : ℤ) (u : Bool×Bool) (x : SpinPair) :
    weightedDisagreement (updateSpinPair j u x) =
      weightedDisagreement x+(1/2:ℝ)^Encodable.encode j *
        ((if u.1≠u.2 then 1 else 0)-siteMismatch j x) := by
  let y := updateSpinPair j u x
  have hs (z : SpinPair) : Summable (fun i : ℤ=>weightedDisagreementTerm i z) :=
    Summable.of_norm_bounded summable_geometric_two_encode (fun i=>weightedDisagreementTerm_norm i z)
  have he : weightedDisagreement y-weightedDisagreement x =
      (1/2:ℝ)^Encodable.encode j*((if u.1≠u.2 then 1 else 0)-siteMismatch j x) := by
    change (∑' i : ℤ, weightedDisagreementTerm i y)-(∑' i : ℤ,weightedDisagreementTerm i x)=_
    rw [← (hs y).tsum_sub (hs x)]
    rw [tsum_eq_single j]
    · simp only [weightedDisagreementTerm,y,updateSpinPair,update_self,siteMismatch]
      split <;> split <;> ring
    · intro i hi
      simp [weightedDisagreementTerm,y,updateSpinPair,update_of_ne hi]
  change weightedDisagreement y = _
  linarith

theorem jointHeatBath_cost_point (a b : ℕ→ℝ) (j : ℤ) (x : SpinPair) :
    (∑ u : Bool×Bool, couplingCoinWeight a b j u x * weightedDisagreement (updateSpinPair j u x)) =
      weightedDisagreement x + (1/2:ℝ)^Encodable.encode j *
        (|generalPairKernel a j x.1 - generalPairKernel b j x.2| - siteMismatch j x) := by
  let c := (1/2:ℝ)^Encodable.encode j
  let p := generalPairKernel a j x.1
  let q := generalPairKernel b j x.2
  have hD : (∑ u : Bool×Bool, jointCoin p q u.1 u.2 * (if u.1≠u.2 then (1:ℝ) else 0)) = |p-q| := by
    simp only [Fintype.sum_prod_type,mul_ite,mul_one,mul_zero]
    exact jointCoin_discrepancy p q
  simp_rw [weightedDisagreement_update_eq,couplingCoinWeight]
  change (∑ u : Bool×Bool,jointCoin p q u.1 u.2 *
    (weightedDisagreement x+c*((if u.1≠u.2 then 1 else 0)-siteMismatch j x))) = _
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,jointCoin_total,one_mul]
  have hc (u : Bool×Bool) :
      jointCoin p q u.1 u.2 * (c*((if u.1≠u.2 then 1 else 0)-siteMismatch j x)) =
        c*(jointCoin p q u.1 u.2 * (if u.1≠u.2 then 1 else 0)-jointCoin p q u.1 u.2*siteMismatch j x) := by ring
  simp only [hc,← Finset.mul_sum,Finset.sum_sub_distrib,hD,← Finset.sum_mul,jointCoin_total,one_mul]
  rfl

theorem infinite_optimal_coupling_site_update_bound (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (j : ℤ) (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (γ : Measure SpinPair) [IsProbabilityMeasure γ] (hγ : InfiniteCoupling μ ν γ)
    (hμ : pairHeatBathLaw a j μ=μ) (hν : pairHeatBathLaw b j ν=ν)
    (hmin : ∀ κ : Measure SpinPair, IsProbabilityMeasure κ → InfiniteCoupling μ ν κ →
        (∫ x,weightedDisagreement x ∂γ) ≤ ∫ x,weightedDisagreement x ∂κ) :
    (∫ x,siteMismatch j x ∂γ) ≤ ∫ x,|generalPairKernel a j x.1-generalPairKernel b j x.2| ∂γ := by
  let κ := jointInfiniteHeatBath a b j γ
  have hh := hmin κ (jointInfiniteHeatBath_probability a b ha hb j γ)
    (jointInfiniteHeatBath_marginals a b ha hb j μ ν γ hγ hμ hν)
  change (∫ x,weightedDisagreement x ∂γ) ≤ ∫ x,weightedDisagreement x ∂κ at hh
  rw [jointInfiniteHeatBath_integral a b ha hb j γ weightedDisagreement] at hh
  simp_rw [jointHeatBath_cost_point] at hh
  let P (x : SpinPair) := |generalPairKernel a j x.1-generalPairKernel b j x.2|
  let c : ℝ := (1/2)^Encodable.encode j
  have hc : 0<c := by dsimp [c]; positivity
  have hp : Continuous P :=
    (((generalPairKernel_continuous a ha j).comp continuous_fst).sub
      ((generalPairKernel_continuous b hb j).comp continuous_snd)).abs
  have hd : Continuous (fun x => P x-siteMismatch j x) := hp.sub (siteMismatch_cont j)
  have hiP := hp.integrable_of_hasCompactSupport (μ:=γ) (HasCompactSupport.of_compactSpace _)
  have hiS := (siteMismatch_cont j).integrable_of_hasCompactSupport (μ:=γ) (HasCompactSupport.of_compactSpace _)
  have he : (∫ x,weightedDisagreement x+c*(P x-siteMismatch j x) ∂γ) =
      (∫ x,weightedDisagreement x ∂γ)+c*((∫ x,P x ∂γ)-(∫ x,siteMismatch j x ∂γ)) := by
    have hW : Integrable (⇑weightedDisagreement) γ :=
      weightedDisagreement.continuous.integrable_of_hasCompactSupport weightedDisagreement.hasCompactSupport
    calc
      _ = (∫ x,weightedDisagreement x ∂γ) + (∫ x,c*(P x-siteMismatch j x) ∂γ) :=
        integral_add hW ((hiP.sub hiS).const_mul c)
      _ = _ := by rw [integral_const_mul,integral_sub hiP hiS]
  change (∫ x,weightedDisagreement x ∂γ) ≤
    (∫ x,weightedDisagreement x+c*(P x-siteMismatch j x) ∂γ) at hh
  rw [he] at hh
  have hn : 0≤c*((∫ x,P x ∂γ)-(∫ x,siteMismatch j x ∂γ)) := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hc)
#print axioms infinite_optimal_coupling_site_update_bound
end GibbsFit.Binary

