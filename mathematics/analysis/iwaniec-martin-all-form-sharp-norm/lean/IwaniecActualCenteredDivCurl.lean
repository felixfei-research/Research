import IwaniecActualStrongAngleEndpoint

/-! The periodic div–curl pairing of §3 is obtained by genuine
commuting skew centered differences and exterior nilpotence, then
strong L² limits. The zero-mean terms follow from actual shift
invariance. No separate distributional div–curl assertion is used. -/
set_option maxHeartbeats 2200000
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

theorem actualL2Coefficient_exterior_anticommute (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (i j : d) (u : H2 μ U) :
    actualL2Coefficient (B i) (actualL2Coefficient (B j) u)+
      actualL2Coefficient (B j) (actualL2Coefficient (B i) u)=0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (actualL2Coefficient (B i) (actualL2Coefficient (B j) u))
      (actualL2Coefficient (B j) (actualL2Coefficient (B i) u)),
    actualL2Coefficient_rep (B i) (actualL2Coefficient (B j) u),
    actualL2Coefficient_rep (B j) (actualL2Coefficient (B i) u),
    actualL2Coefficient_rep (B j) u,actualL2Coefficient_rep (B i) u,Lp.coeFn_zero U 2 μ] with q h0 h1 h2 h3 h4 hz
  rw [h0]
  change actualL2Coefficient (B i) (actualL2Coefficient (B j) u) q+
    actualL2Coefficient (B j) (actualL2Coefficient (B i) u) q=(0:H2 μ U) q
  rw [h1,h2,h3,h4,hz]
  exact hB i j (u q)

def actualCenteredExterior (B : d→U→L[ℝ]U) (y : d→ActualTorus d) (t : ℝ)
    (u : H2 μ U) : H2 μ U :=
  ∑ j,actualL2Coefficient (B j) (actualCenteredDifference (y j) t u)

theorem actual_centered_exterior_zero_square (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (y : d→ActualTorus d) (t : ℝ) (u : H2 μ U) :
    actualCenteredExterior B y t (actualCenteredExterior B y t u)=0 := by
  let D (j : d) : H2 μ U→L[ℝ]H2 μ U := actualCenteredDifference (y j) t
  let A (j : d) := actualL2Coefficient («d»:=d) (B j)
  let F (i j : d) := A i (A j (D i (D j u)))
  have hEq : actualCenteredExterior B y t (actualCenteredExterior B y t u)=∑ i,∑ j,F i j := by
    unfold actualCenteredExterior
    simp only [map_sum,actualCenteredDifference_coefficient]
    rfl
  rw [hEq]
  have hAnti (i j : d) : F i j+F j i=0 := by
    dsimp [F,A,D]
    rw [actualCenteredDifference_commute (y j) (y i) t t]
    exact actualL2Coefficient_exterior_anticommute B hB i j _
  have hSum : (∑ i,∑ j,F i j)+(∑ i,∑ j,F i j)=0 := by
    nth_rewrite 2 [Finset.sum_comm]
    rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,hAnti,Finset.sum_const_zero]
  have h2 : (2:ℝ) • (∑ i,∑ j,F i j)=0 := by rw [two_smul]; exact hSum
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem actual_centered_exterior_adj (B : d→U→L[ℝ]U)
    (y : d→ActualTorus d) (t : ℝ) (u v : H2 μ U) :
    ⟪actualCenteredExterior B y t u,v⟫=
      -⟪u,actualCenteredExterior (fun j=>(B j).adjoint) y t v⟫ := by
  unfold actualCenteredExterior
  rw [sum_inner,inner_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [actualL2Coefficient_adj,actualCenteredDifference_skew,actualCenteredDifference_coefficient]

theorem actual_centered_div_curl (B : d→U→L[ℝ]U) (hB : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (y : d→ActualTorus d) (t : ℝ) (u v : H2 μ U) :
    ⟪actualCenteredExterior B y t u,actualCenteredExterior (fun j=>(B j).adjoint) y t v⟫=0 := by
  have h := actual_centered_exterior_adj B y t (actualCenteredExterior B y t u) v
  rw [actual_centered_exterior_zero_square B hB,inner_zero_left] at h
  linarith only [h]

theorem actual_centered_exterior_strong_limit (B : d→U→L[ℝ]U)
    (y : ℕ→d→ActualTorus d) (ts : ℕ→ℝ) (u : H2 μ U) (Du : d→H2 μ U)
    (hu : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) u) atTop (𝓝 (Du j))) :
    Tendsto (fun k=>actualCenteredExterior B (y k) (ts k) u) atTop
      (𝓝 (∑ j,actualL2Coefficient (B j) (Du j))) := by
  unfold actualCenteredExterior
  exact tendsto_finset_sum _ (fun j _=>(((actualL2Coefficient («d»:=d) (B j)).continuous.tendsto (Du j)).comp (hu j)))

theorem actual_periodic_div_curl_from_centered_limits (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (y : ℕ→d→ActualTorus d) (ts : ℕ→ℝ) (u v : H2 μ U) (Du Dv : d→H2 μ U)
    (hu : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) u) atTop (𝓝 (Du j)))
    (hv : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) v) atTop (𝓝 (Dv j))) :
    ⟪∑ j,actualL2Coefficient (B j) (Du j),∑ j,actualL2Coefficient (B j).adjoint (Dv j)⟫=0 := by
  have h1 := actual_centered_exterior_strong_limit B y ts u Du hu
  have h2 := actual_centered_exterior_strong_limit (fun j=>(B j).adjoint) y ts v Dv hv
  have h := h1.inner h2 (𝕜:=ℝ)
  have hz : (fun k=>⟪actualCenteredExterior B (y k) (ts k) u,
      actualCenteredExterior (fun j=>(B j).adjoint) (y k) (ts k) v⟫)=(fun _ : ℕ=>(0:ℝ)) :=
    funext (fun k=>actual_centered_div_curl B hB (y k) (ts k) u v)
  rw [hz] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem actual_exterior_limit_constant_pairing (B : d→U→L[ℝ]U) (a : U)
    (y : ℕ→d→ActualTorus d) (ts : ℕ→ℝ) (u : H2 μ U) (Du : d→H2 μ U)
    (hu : ∀ j,Tendsto (fun k=>actualCenteredDifference (y k j) (ts k) u) atTop (𝓝 (Du j))) :
    ⟪actualConstantL2 a,∑ j,actualL2Coefficient (B j) (Du j)⟫=0 := by
  have h := (tendsto_const_nhds (x:=actualConstantL2 («d»:=d) a)).inner (actual_centered_exterior_strong_limit B y ts u Du hu) (𝕜:=ℝ)
  have he : (fun k=>⟪actualConstantL2 a,actualCenteredExterior B (y k) (ts k) u⟫)=(fun _ : ℕ=>(0:ℝ)) := by
    funext k
    unfold actualCenteredExterior
    rw [inner_sum]
    simp_rw [actual_centered_constant_coefficient_pairing,Finset.sum_const_zero]
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

#print axioms IwaniecMartin.actual_centered_exterior_zero_square
#print axioms IwaniecMartin.actual_centered_exterior_adj
#print axioms IwaniecMartin.actual_periodic_div_curl_from_centered_limits
#print axioms IwaniecMartin.actual_exterior_limit_constant_pairing
end IwaniecMartin
