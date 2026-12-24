import IwaniecActualEuclideanCutoff

/-! Multiplying physical primitives by the actual compact cutoff
gives compact C¹ primitives and the literal product-rule exterior
field. Its annular error has integrable polynomial decay. -/
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def actualCutoffPrimitive (F : ActualEuclideanC1Test d U) (L : ℝ) (hL : 0<L) :
    ActualEuclideanC1Test d U where
  value := ⟨fun x=>(actualEuclideanCutoff L hL).value x • F.value x,
    (actualEuclideanCutoff L hL).value.continuous.smul F.value.continuous⟩
  jet j := ⟨fun x=>(actualEuclideanCutoff L hL).value x • F.jet j x+
      (actualEuclideanCutoff L hL).jet j x • F.value x,
    ((actualEuclideanCutoff L hL).value.continuous.smul (F.jet j).continuous).add
      (((actualEuclideanCutoff L hL).jet j).continuous.smul F.value.continuous)⟩
  derivative x j := by
    have h := ((actualEuclideanCutoff L hL).derivative x j).smul (F.derivative x j)
    simpa only [zero_smul,add_zero,add_comm] using h

theorem actual_cutoff_primitive_support (F : ActualEuclideanC1Test d U) (L : ℝ) (hL : 0<L) :
    ActualCubeSupport (2*L) (actualCutoffPrimitive F L hL).value ∧
      ∀ j,ActualCubeSupport (2*L) ((actualCutoffPrimitive F L hL).jet j) := by
  constructor
  · intro x hx
    change (actualEuclideanCutoff L hL).value x • F.value x=0
    rw [actual_euclidean_cutoff_support L hL x hx,zero_smul]
  · intro j x hx
    change (actualEuclideanCutoff L hL).value x • F.jet j x+
      (actualEuclideanCutoff L hL).jet j x • F.value x=0
    rw [actual_euclidean_cutoff_support L hL x hx,actual_euclidean_cutoff_jet_support L hL j x hx,zero_smul,zero_smul,add_zero]

def actualCutoffExteriorError (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U) (L : ℝ) (hL : 0<L) (x : d→ℝ) : U :=
  ∑ j,(actualEuclideanCutoff L hL).jet j x • B j (F.value x)

theorem actual_cutoff_exterior_decomposition (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U)
    (L : ℝ) (hL : 0<L) (x : d→ℝ) :
    actualEuclideanExteriorContinuous B (actualCutoffPrimitive F L hL) x=
      (actualEuclideanCutoff L hL).value x • actualEuclideanExteriorContinuous B F x+
      actualCutoffExteriorError B F L hL x := by
  unfold actualCutoffExteriorError
  change (∑ j,B j ((actualEuclideanCutoff L hL).value x • F.jet j x+
      (actualEuclideanCutoff L hL).jet j x • F.value x))=
    (actualEuclideanCutoff L hL).value x • (∑ j,B j (F.jet j x))+
      ∑ j,(actualEuclideanCutoff L hL).jet j x • B j (F.value x)
  simp only [map_add,map_smul,Finset.sum_add_distrib,Finset.smul_sum]

theorem actual_cutoff_exterior_equal_inside (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U)
    (L : ℝ) (hL : 0<L) (x : d→ℝ) (hx : ‖x‖≤L) :
    actualEuclideanExteriorContinuous B (actualCutoffPrimitive F L hL) x=
      actualEuclideanExteriorContinuous B F x := by
  rw [actual_cutoff_exterior_decomposition,actual_euclidean_cutoff_one L hL x hx,one_smul]
  unfold actualCutoffExteriorError
  simp only [actual_euclidean_cutoff_jet_plateau L hL _ x hx,zero_smul,Finset.sum_const_zero,add_zero]

theorem actual_cutoff_exterior_error_polynomial_bound (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U)
    (L C K N : ℝ) (hL : 1≤L) (hC : 0≤C) (hK : 0≤K)
    (hD : ∀ t,|deriv actualFlatCutoff t|≤K)
    (hF : ∀ x,‖F.value x‖≤C*(1+‖x‖)^(1-N))
    (x : d→ℝ) :
    ‖actualCutoffExteriorError B F L (by linarith) x‖≤
      (3*K*C*(∑ j,‖B j‖))*(1+‖x‖)^(-N) := by
  have hLp : 0<L := by linarith
  let A := 3*K*C*(∑ j,‖B j‖)
  have hA : 0≤A := by dsimp [A]; positivity
  by_cases hx : ‖x‖≤2*L
  · have hInv : L⁻¹≤3/(1+‖x‖) := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hLp (by positivity)).mpr
      linarith only [hL,hx]
    have hNorm (j : d) : ‖(actualEuclideanCutoff L hLp).jet j x • B j (F.value x)‖≤
        (3*K*C*‖B j‖)*(1+‖x‖)^(-N) := by
      rw [norm_smul,Real.norm_eq_abs]
      have hjet := actual_euclidean_cutoff_jet_bound L hLp K hK hD j x
      have hB := (B j).le_opNorm (F.value x)
      have h1 : K/L≤K*(3/(1+‖x‖)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hInv hK
      have h2 : ‖B j (F.value x)‖≤‖B j‖*(C*(1+‖x‖)^(1-N)) :=
        hB.trans (mul_le_mul_of_nonneg_left (hF x) (norm_nonneg _))
      have h3 := mul_le_mul (hjet.trans h1) h2 (norm_nonneg _) (by positivity)
      apply h3.trans_eq
      have hR : 0<1+‖x‖ := by positivity
      rw [div_eq_mul_inv,←Real.rpow_neg_one,show 1-N=1+(-N) by ring,
        Real.rpow_add hR,Real.rpow_one]
      rw [show (1+‖x‖)^(-1:ℝ)= (1+‖x‖)⁻¹ by rw [Real.rpow_neg_one]]
      field_simp [hR.ne'] <;> ring
    unfold actualCutoffExteriorError
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun j _=>hNorm j)).trans_eq
    rw [←Finset.sum_mul,←Finset.mul_sum]
  · have h : ∃ k : d,2*L≤|x k| := by
      by_contra hn
      push_neg at hn
      apply hx
      exact (pi_norm_le_iff_of_nonneg (by positivity : 0≤2*L)).mpr (fun k=>by simpa [Real.norm_eq_abs] using (hn k).le)
    unfold actualCutoffExteriorError
    simp only [actual_euclidean_cutoff_jet_support L hLp _ x h,zero_smul,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg hA (Real.rpow_nonneg (by positivity) _)

theorem actual_cutoff_exterior_polynomial_dominated (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U)
    (L C D K N : ℝ) (hL : 1≤L) (hC : 0≤C) (hD : 0≤D) (hK : 0≤K)
    (hDer : ∀ t,|deriv actualFlatCutoff t|≤K)
    (hF : ∀ x,‖F.value x‖≤C*(1+‖x‖)^(1-N))
    (hExt : ∀ x,‖actualEuclideanExteriorContinuous B F x‖≤D*(1+‖x‖)^(-N))
    (x : d→ℝ) :
    ‖actualEuclideanExteriorContinuous B (actualCutoffPrimitive F L (by linarith)) x‖≤
      (D+3*K*C*(∑ j,‖B j‖))*(1+‖x‖)^(-N) := by
  have hLp : 0<L := by linarith
  rw [actual_cutoff_exterior_decomposition]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (actual_euclidean_cutoff_bounds L hLp x).1]
  have h1 := mul_le_mul_of_nonneg_right (actual_euclidean_cutoff_bounds L hLp x).2
    (norm_nonneg (actualEuclideanExteriorContinuous B F x))
  rw [one_mul] at h1
  have h2 := (h1.trans (hExt x))
  have h3 := actual_cutoff_exterior_error_polynomial_bound B F L C K N hL hC hK hDer hF x
  exact (add_le_add h2 h3).trans_eq (by ring)

#print axioms IwaniecMartin.actualCutoffPrimitive
#print axioms IwaniecMartin.actual_cutoff_primitive_support
#print axioms IwaniecMartin.actual_cutoff_exterior_decomposition
#print axioms IwaniecMartin.actual_cutoff_exterior_equal_inside
#print axioms IwaniecMartin.actual_cutoff_exterior_error_polynomial_bound
#print axioms IwaniecMartin.actual_cutoff_exterior_polynomial_dominated
end IwaniecMartin
