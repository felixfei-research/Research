import IwaniecActualContactAngleEndpoint

/-! The actual cutoff jets satisfy the uniform c·t smallness used in
(2.5) once the true mollified field has radius bound and t-scaled
directional derivative bounds. This makes the cutoff variation bound
a deduction rather than a separate uniform-in-test assumption. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem actualSmoothTransition_deriv_one (x : ℝ) (hx : 1≤x) :
    deriv Real.smoothTransition x=0 := by
  have hmax : IsLocalMax Real.smoothTransition x := by
    apply IsMaxOn.isLocalMax (s:=Set.univ) _ (by simp)
    intro y hy
    rw [Real.smoothTransition.one_of_one_le hx]
    exact Real.smoothTransition.le_one _
  exact hmax.deriv_eq_zero

theorem actualSmoothTransition_deriv_uniform :
    ∃ K : ℝ,0≤K ∧ ∀ x,|deriv Real.smoothTransition x|≤K := by
  have hC : Continuous (fun x=>|deriv Real.smoothTransition x|) :=
    ((Real.smoothTransition.contDiff (n:=1)).continuous_deriv_one).abs
  obtain ⟨m,hm,hmax⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_isMaxOn
    ⟨0,by norm_num⟩ hC.continuousOn
  let K := |deriv Real.smoothTransition m|
  refine ⟨K,abs_nonneg _,?_⟩
  intro x
  by_cases hx : x∈Icc (0:ℝ) 1
  · exact hmax hx
  · have hh : x≤0 ∨ 1≤x := by
      rw [mem_Icc] at hx
      push_neg at hx
      by_cases h0 : x≤0
      · exact Or.inl h0
      · exact Or.inr (hx (le_of_lt (lt_of_not_ge h0))).le
    rcases hh with h0|h1
    · rw [actualSmoothTransition_deriv_zero _ h0,abs_zero]; exact abs_nonneg _
    · rw [actualSmoothTransition_deriv_one _ h1,abs_zero]; exact abs_nonneg _

theorem actualSlackJet_bound (S : ℝ) (z v : U) (K : ℝ)
    (hK : 0≤K) (hD : ∀ x,|deriv Real.smoothTransition x|≤K) :
    |actualSlackJet S z v|≤K*(2*‖z‖*‖v‖) := by
  unfold actualSlackJet
  rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply mul_le_mul (hD _) _ (mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg _)) hK
  calc
    2*|⟪z,v⟫| ≤ 2*(‖z‖*‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (by norm_num : (0:ℝ)≤2)
    _ = _ := by ring

theorem actual_scaled_slack_test_exterior_bound (B : d→U→L[ℝ]U)
    (R A : ℝ) (hR : 0≤R) (hA : 0≤A) (ts : ℕ→ℝ) (ht : ∀ k,0<ts k)
    (ht1 : ∀ k,ts k≤1)
    (zs : ℕ→ActualTorusC1Test d U)
    (hZ : ∀ k q,‖(zs k).value q‖≤R)
    (hJet : ∀ k j q,ts k*‖(zs k).jet j q‖≤A)
    (S : ℝ) (φ : ActualTorusC1Test d U) (ε : ℝ) (hε : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ k q,
      ‖(c*ts k) • actualExteriorContinuous B (actualSlackTest S (zs k) φ) q‖≤ε := by
  obtain ⟨K,hK,hD⟩ := actualSmoothTransition_deriv_uniform
  let M (j : d) := ‖B j‖*(‖φ.jet j‖+2*K*R*A*‖φ.value‖)
  let C := ∑ j,M j
  have hC : 0≤C := Finset.sum_nonneg (fun j _=>by dsimp [M]; positivity)
  let c := ε/(C+1)
  have hc : 0<c := div_pos hε (by positivity)
  refine ⟨c,hc,?_⟩
  intro k q
  have htest (j : d) : ts k*‖(actualSlackTest S (zs k) φ).jet j q‖≤
      ‖φ.jet j‖+2*K*R*A*‖φ.value‖ := by
    let z := (zs k).value q
    let v := (zs k).jet j q
    let χ := actualSlackCutoff S z
    let χ' := actualSlackJet S z v
    have hχ : |χ|≤1 := by
      unfold χ actualSlackCutoff
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hχ' := actualSlackJet_bound S z v K hK hD
    have h1 : ts k*(|χ| * ‖φ.jet j q‖)≤‖φ.jet j‖ := by
      calc
        _ ≤ ts k*‖φ.jet j q‖ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hχ) (ht k).le
        _ ≤ ‖φ.jet j q‖ := mul_le_of_le_one_left (norm_nonneg _) (ht1 k)
        _ ≤ _ := ContinuousMap.norm_coe_le_norm _ _
    have h2 : ts k* |χ'| ≤ 2*K*R*A := by
      calc
        _ ≤ ts k*(K*(2*‖z‖*‖v‖)) := mul_le_mul_of_nonneg_left hχ' (ht k).le
        _ = (2*K*‖z‖)*(ts k*‖v‖) := by ring
        _ ≤ (2*K*R)*A := mul_le_mul
          (mul_le_mul_of_nonneg_left (hZ k q) (by positivity)) (hJet k j q)
          (mul_nonneg (ht k).le (norm_nonneg v)) (by positivity)
        _ = _ := by ring
    have h3 : ts k*(|χ'| * ‖φ.value q‖)≤2*K*R*A*‖φ.value‖ := by
      rw [←mul_assoc]
      exact mul_le_mul h2 (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (by positivity)
    change ts k*‖χ • φ.jet j q+χ' • φ.value q‖≤_
    have h4 := mul_le_mul_of_nonneg_left (norm_add_le (χ • φ.jet j q) (χ' • φ.value q)) (ht k).le
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add] at h4
    linarith only [h4,h1,h3]
  have hExt : ts k*‖actualExteriorContinuous B (actualSlackTest S (zs k) φ) q‖≤C := by
    change ts k*‖∑ j,B j ((actualSlackTest S (zs k) φ).jet j q)‖≤∑ j,M j
    calc
      _ ≤ ts k*(∑ j,‖B j ((actualSlackTest S (zs k) φ).jet j q)‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (ht k).le
      _ = ∑ j,ts k*‖B j ((actualSlackTest S (zs k) φ).jet j q)‖ := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ ts k*(‖B j‖*‖(actualSlackTest S (zs k) φ).jet j q‖) :=
            mul_le_mul_of_nonneg_left ((B j).le_opNorm _) (ht k).le
          _ = ‖B j‖*(ts k*‖(actualSlackTest S (zs k) φ).jet j q‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (htest j) (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc.le (ht k).le)]
  calc
    _ = c*(ts k*‖actualExteriorContinuous B (actualSlackTest S (zs k) φ) q‖) := by ring
    _ ≤ c*C := mul_le_mul_of_nonneg_left hExt hc.le
    _ ≤ ε := by
      dsimp [c]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity : 0<C+1)).mpr (by nlinarith only [hε])

#print axioms IwaniecMartin.actualSmoothTransition_deriv_uniform
#print axioms IwaniecMartin.actualSlackJet_bound
#print axioms IwaniecMartin.actual_scaled_slack_test_exterior_bound
end IwaniecMartin
