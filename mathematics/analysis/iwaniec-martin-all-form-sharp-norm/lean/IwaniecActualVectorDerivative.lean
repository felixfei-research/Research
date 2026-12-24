import IwaniecActualComplexDerivative

/-! Finite-dimensional real coefficient-valued Haar L² fields inherit
the actual strong centered derivative from their complex scalar
coordinate projections. The reconstruction uses the actual finite
orthonormal coefficient basis, not a regularity axiom. -/
set_option maxHeartbeats 1900000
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
variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem actual_torus_coefficient_shift (A : U→L[ℝ]V) (y : ActualTorus d) (u : H2 μ U) :
    actualTorusShift y (A.compLpL 2 μ u)=A.compLpL 2 μ (actualTorusShift y u) := by
  apply Lp.ext
  have hre := (A.coeFn_compLpL (p:=2) u).comp_tendsto
    (actualTorusTranslation_preserving y).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hre,actualTorusShift_rep y (A.compLpL 2 μ u),
    A.coeFn_compLpL (p:=2) (actualTorusShift y u),actualTorusShift_rep y u] with q hr hs ha hu
  change A.compLpL 2 μ u (q+y)=A (u (q+y)) at hr
  rw [hs,hr,ha,hu]

theorem actual_torus_coefficient_centered (A : U→L[ℝ]V) (y : ActualTorus d) (t : ℝ) (u : H2 μ U) :
    actualCenteredDifference y t (A.compLpL 2 μ u)=A.compLpL 2 μ (actualCenteredDifference y t u) := by
  rw [actualCenteredDifference_apply,actualCenteredDifference_apply,map_smul,map_sub,
     actual_torus_coefficient_shift,actual_torus_coefficient_shift]

theorem actual_torus_coefficient_composition (A : U→L[ℝ]V) (C : V→L[ℝ]W) (u : H2 μ U) :
    C.compLpL 2 μ (A.compLpL 2 μ u)=(C.comp A).compLpL 2 μ u := by
  apply Lp.ext
  filter_upwards [C.coeFn_compLpL (p:=2) (A.compLpL 2 μ u),A.coeFn_compLpL (p:=2) u,
    (C.comp A).coeFn_compLpL (p:=2) u] with q h1 h2 h3
  rw [h1,h2,h3]
  rfl

def actualComplexCoordinate (b : U) : U→L[ℝ]ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ b)

def actualRealCoordinateInsert (b : U) : ℂ→L[ℝ]U :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight b).comp Complex.reCLM

theorem actualLp_finset_sum_rep {ι : Type*} (s : Finset ι) (f : ι→H2 μ U) :
    ∀ᵐ q ∂μ,(∑ i∈s,f i) q=∑ i∈s,f i q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Lp.coeFn_zero U 2 μ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (f i) (∑ j∈s,f j)] with q hq ha
    rw [ha]
    change f i q+(∑ j∈s,f j) q = _
    rw [hq]

theorem actual_coordinate_reconstruct [FiniteDimensional ℝ U] (u : H2 μ U) :
    let b := stdOrthonormalBasis ℝ U
    (∑ i, (actualRealCoordinateInsert (b i)).compLpL 2 μ
        ((actualComplexCoordinate (b i)).compLpL 2 μ u))=u := by
  let b := stdOrthonormalBasis ℝ U
  dsimp only
  simp_rw [actual_torus_coefficient_composition]
  apply Lp.ext
  have hAll : ∀ᵐ q ∂μ,∀ i,((actualRealCoordinateInsert (b i)).comp
    (actualComplexCoordinate (b i))).compLpL 2 μ u q=(inner ℝ (b i) (u q)) • b i := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [((actualRealCoordinateInsert (b i)).comp (actualComplexCoordinate (b i))).coeFn_compLpL (p:=2) u] with q h
    rw [h]
    simp [actualRealCoordinateInsert,actualComplexCoordinate]
  filter_upwards [hAll,actualLp_finset_sum_rep Finset.univ
    (fun i=>((actualRealCoordinateInsert (b i)).comp (actualComplexCoordinate (b i))).compLpL 2 μ u)] with q h hsum
  rw [hsum]
  simp_rw [h]
  simpa [b] using (stdOrthonormalBasis ℝ U).sum_repr' (u q)

theorem actual_real_centered_derivative_exists [FiniteDimensional ℝ U] (u : H2 μ U) (j : d)
    (ts : ℕ→ℝ) (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ k,ts k≠0)
    (K : ℝ) (hBound : ∀ k,‖actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u‖≤K) :
    ∃ Du : H2 μ U,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u)
      atTop (𝓝 Du) := by
  let b := stdOrthonormalBasis ℝ U
  let A (i : Fin (Module.finrank ℝ U)) := actualComplexCoordinate (b i)
  let C (i : Fin (Module.finrank ℝ U)) := actualRealCoordinateInsert (b i)
  have hExist (i : Fin (Module.finrank ℝ U)) :
      ∃ v : H2 μ ℂ,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k)
        ((A i).compLpL 2 μ u)) atTop (𝓝 v) := by
    apply actual_complex_centered_derivative_exists _ j ts ht0 htn (‖(A i).compLpL 2 μ‖*K)
    intro k
    rw [actual_torus_coefficient_centered]
    exact (((A i).compLpL 2 μ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBound k) (norm_nonneg _))
  choose v hv using hExist
  refine ⟨∑ i,(C i).compLpL 2 μ (v i),?_⟩
  have hL := tendsto_finset_sum (Finset.univ : Finset (Fin (Module.finrank ℝ U)))
    (fun i _=>((((C i).compLpL 2 μ).continuous.tendsto (v i)).comp (hv i)))
  apply hL.congr'
  filter_upwards [] with k
  simp_rw [actual_torus_coefficient_centered]
  change (∑ i, (actualRealCoordinateInsert (b i)).compLpL 2 μ
    ((actualComplexCoordinate (b i)).compLpL 2 μ (actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u)))=
      actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u
  exact actual_coordinate_reconstruct _

#print axioms IwaniecMartin.actual_torus_coefficient_centered
#print axioms IwaniecMartin.actual_coordinate_reconstruct
#print axioms IwaniecMartin.actual_real_centered_derivative_exists
end IwaniecMartin
