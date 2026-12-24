import IwaniecActualCommutingSkewHodge

/-! Actual bounded centered difference operators on the flat Haar torus
are skew-adjoint and commute. Constant-coefficient continuous linear
maps lift to the actual L² space, preserving adjointness and commuting
with these geometric differences. -/
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "μ" => actualTorusHaar d

theorem actualTorusShift_add (x y : ActualTorus d) (v : H2 μ U) :
    actualTorusShift x (actualTorusShift y v)=actualTorusShift (x+y) v := by
  apply Lp.ext
  have h1 := (actualTorusShift_rep y v).comp_tendsto (actualTorusTranslation_preserving x).quasiMeasurePreserving.tendsto_ae
  filter_upwards [actualTorusShift_rep x (actualTorusShift y v),h1,actualTorusShift_rep (x+y) v] with q hx hy hxy
  change actualTorusShift y v (q+x)=v ((q+x)+y) at hy
  change actualTorusShift x (actualTorusShift y v) q=actualTorusShift (x+y) v q
  rw [hx,hy,hxy,add_assoc]

def actualCenteredDifference (y : ActualTorus d) (t : ℝ) : H2 μ U→L[ℝ]H2 μ U :=
  (2*t)⁻¹ • ((actualTorusShift (E:=U) y).toLinearIsometry.toContinuousLinearMap-(actualTorusShift (E:=U) (-y)).toLinearIsometry.toContinuousLinearMap)

theorem actualCenteredDifference_apply (y : ActualTorus d) (t : ℝ) (v : H2 μ U) :
    actualCenteredDifference y t v=(2*t)⁻¹ • (actualTorusShift y v-actualTorusShift (-y) v) := rfl

theorem actualCenteredDifference_skew (y : ActualTorus d) (t : ℝ) (u v : H2 μ U) :
    ⟪actualCenteredDifference y t u,v⟫= -⟪u,actualCenteredDifference y t v⟫ := by
  rw [actualCenteredDifference_apply,actualCenteredDifference_apply,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,
    (actualTorusShift (E:=U) y).inner_map_eq_flip u v,(actualTorusShift (E:=U) (-y)).inner_map_eq_flip u v,
    actualTorusShift_inverse,actualTorusShift_inverse,neg_neg]
  ring

theorem actualCenteredDifference_commute (x y : ActualTorus d) (s t : ℝ) (v : H2 μ U) :
    actualCenteredDifference x s (actualCenteredDifference y t v)=
      actualCenteredDifference y t (actualCenteredDifference x s v) := by
  simp only [actualCenteredDifference_apply,map_smul,map_sub,smul_sub,smul_smul,actualTorusShift_add]
  rw [show x+y=y+x from add_comm _ _,show x+ -y= -y+x from add_comm _ _,
    show -x+y=y+ -x from add_comm _ _,show -x + -y= -y + -x from add_comm _ _,
    mul_comm ((2*s)⁻¹) ((2*t)⁻¹)]
  abel

def actualL2Coefficient (B : U→L[ℝ]U) : H2 μ U→L[ℝ]H2 μ U :=
  B.compLpL 2 μ

theorem actualL2Coefficient_rep (B : U→L[ℝ]U) (v : H2 μ U) :
    (actualL2Coefficient B v : ActualTorus d→U)=ᵐ[μ] fun q=>B (v q) :=
  B.coeFn_compLpL v

theorem actualL2Coefficient_adj (B : U→L[ℝ]U) (u v : H2 μ U) :
    ⟪actualL2Coefficient B u,v⟫=⟪u,actualL2Coefficient B.adjoint v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actualL2Coefficient_rep B u,actualL2Coefficient_rep B.adjoint v] with q h1 h2
  rw [h1,h2,ContinuousLinearMap.adjoint_inner_right]

theorem actualL2Coefficient_shift (B : U→L[ℝ]U) (y : ActualTorus d) (v : H2 μ U) :
    actualTorusShift y (actualL2Coefficient B v) = actualL2Coefficient B (actualTorusShift y v) := by
  apply Lp.ext
  have hre := (actualL2Coefficient_rep B v).comp_tendsto (actualTorusTranslation_preserving y).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hre,actualTorusShift_rep y (actualL2Coefficient B v),actualL2Coefficient_rep B (actualTorusShift y v),
      actualTorusShift_rep y v] with q hr hs hb hv
  change actualL2Coefficient B v (q+y)=B (v (q+y)) at hr
  rw [hs,hr,hb,hv]

theorem actualCenteredDifference_coefficient (B : U→L[ℝ]U) (y : ActualTorus d) (t : ℝ) (v : H2 μ U) :
    actualCenteredDifference y t (actualL2Coefficient B v)=actualL2Coefficient B (actualCenteredDifference y t v) := by
  rw [actualCenteredDifference_apply,actualCenteredDifference_apply,map_smul,map_sub,
    actualL2Coefficient_shift,actualL2Coefficient_shift]

theorem actualL2Coefficient_Clifford (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (i j : d) (v : H2 μ U) :
    actualL2Coefficient (B i).adjoint (actualL2Coefficient (B j) v)+
      actualL2Coefficient (B j) (actualL2Coefficient (B i).adjoint v)=if i=j then v else 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (actualL2Coefficient (B i).adjoint (actualL2Coefficient (B j) v))
      (actualL2Coefficient (B j) (actualL2Coefficient (B i).adjoint v)),
    actualL2Coefficient_rep (B i).adjoint (actualL2Coefficient (B j) v),
    actualL2Coefficient_rep (B j) (actualL2Coefficient (B i).adjoint v),
    actualL2Coefficient_rep (B j) v,actualL2Coefficient_rep (B i).adjoint v,Lp.coeFn_zero U 2 μ] with q h0 h1 h2 h3 h4 hz
  change (actualL2Coefficient (B i).adjoint (actualL2Coefficient (B j) v)+
    actualL2Coefficient (B j) (actualL2Coefficient (B i).adjoint v)) q =
    (if i=j then v else 0) q
  rw [h0]
  change actualL2Coefficient (B i).adjoint (actualL2Coefficient (B j) v) q+
    actualL2Coefficient (B j) (actualL2Coefficient (B i).adjoint v) q = (if i=j then v else 0) q
  rw [h1,h2,h3,h4,hB]
  by_cases hij : i=j
  · simp [hij]
  · simp only [if_neg hij]
    exact hz.symm

theorem actual_centered_periodic_Hodge_identity
    (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (y : d→ActualTorus d) (t : ℝ) (u v : H2 μ U) :
    let D (j : d) := actualCenteredDifference (y j) t
    ⟪∑ i,actualL2Coefficient (B i) (D i u),∑ i,actualL2Coefficient (B i) (D i v)⟫+
      ⟪∑ i,actualL2Coefficient (B i).adjoint (D i u),∑ i,actualL2Coefficient (B i).adjoint (D i v)⟫=
      ∑ i,⟪D i u,D i v⟫ := by
  apply actual_commuting_skew_Hodge_identity
  · intro i x y'
    exact actualCenteredDifference_skew (y i) t x y'
  · intro i j z
    exact actualCenteredDifference_commute (y i) (y j) t t z
  · intro i j z
    exact actualCenteredDifference_coefficient (B j) (y i) t z
  · intro i j z
    exact actualCenteredDifference_coefficient (B j).adjoint (y i) t z
  · intro i x z
    exact actualL2Coefficient_adj (B i) x z
  · intro i j z
    exact actualL2Coefficient_Clifford B hB i j z

#print axioms IwaniecMartin.actualTorusShift_add
#print axioms IwaniecMartin.actualCenteredDifference_skew
#print axioms IwaniecMartin.actualCenteredDifference_commute
#print axioms IwaniecMartin.actualL2Coefficient_adj
#print axioms IwaniecMartin.actualL2Coefficient_shift
#print axioms IwaniecMartin.actualCenteredDifference_coefficient
#print axioms IwaniecMartin.actualL2Coefficient_Clifford
#print axioms IwaniecMartin.actual_centered_periodic_Hodge_identity
end IwaniecMartin

