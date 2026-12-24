import IwaniecActualTransverseScalar

/-! Exact separation of the actual exterior derivative of the
transverse product into two leading plane coefficients and every
transverse derivative. The normalized transverse cutoff jets have
the real inverse-L factor. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualMixedTail (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ)
    (D : Fin (2+m)→ActualExteriorSpace (Fin (2+m))→L[ℝ]ActualExteriorSpace (Fin (2+m)))
    (E : ActualExteriorSpace (Fin (2+m))) (x : Fin 2→ℝ) (y : Fin m→ℝ) :
    ActualExteriorSpace (Fin (2+m)) :=
  ∑ b : Fin m,(B.jet b y*A.value x) • D (Fin.natAdd 2 b) E

theorem actual_mixed_exterior_decomposition (m : ℕ)
    (A : ActualEuclideanC1Test (Fin 2) ℝ) (B : ActualEuclideanC1Test (Fin m) ℝ)
    (D : Fin (2+m)→ActualExteriorSpace (Fin (2+m))→L[ℝ]ActualExteriorSpace (Fin (2+m)))
    (E : ActualExteriorSpace (Fin (2+m))) (x : Fin (2+m)→ℝ) :
    actualEuclideanExteriorContinuous D (actualMixedPrimitive m A B E) x=
      B.value (actualMixedTransverse m x) •
        (∑ a : Fin 2,A.jet a (actualMixedHead m x) • D (Fin.castAdd m a) E)+
      actualMixedTail m A B D E (actualMixedHead m x) (actualMixedTransverse m x) := by
  change (∑ j,D j ((actualMixedPrimitive m A B E).jet j x))=_
  rw [Fin.sum_univ_add]
  simp_rw [actual_mixed_primitive_jet_planar,actual_mixed_primitive_jet_transverse,map_smul,mul_smul]
  rw [Finset.smul_sum]
  simp only [actualMixedTail,mul_smul]

theorem actual_transverse_cutoff_scale (m : ℕ) (L : ℝ) (hL : 0<L) (y : Fin m→ℝ) :
    (actualEuclideanCutoff L hL).value y=(actualEuclideanCutoff 1 (by norm_num)).value (L⁻¹ • y) ∧
    ∀ j,(actualEuclideanCutoff L hL).jet j y=
      L⁻¹*(actualEuclideanCutoff 1 (by norm_num)).jet j (L⁻¹ • y) := by
  have he (j : Fin m) : (L⁻¹ • y) j/1=y j/L := by simp [div_eq_mul_inv,mul_comm]
  constructor
  · change (∏ j,actualFlatCutoff (y j/L))=∏ j,actualFlatCutoff ((L⁻¹ • y) j/1)
    simp_rw [he]
  · intro j
    change L⁻¹*deriv actualFlatCutoff (y j/L)*(∏ i∈Finset.univ.erase j,actualFlatCutoff (y i/L))=
      L⁻¹*((1:ℝ)⁻¹*deriv actualFlatCutoff ((L⁻¹ • y) j/1)*
        (∏ i∈Finset.univ.erase j,actualFlatCutoff ((L⁻¹ • y) i/1)))
    simp_rw [he]
    ring

theorem actual_mixed_tail_scale (m : ℕ) (L : ℝ) (hL : 0<L)
    (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (D : Fin (2+m)→ActualExteriorSpace (Fin (2+m))→L[ℝ]ActualExteriorSpace (Fin (2+m)))
    (E : ActualExteriorSpace (Fin (2+m))) (x : Fin 2→ℝ) (y : Fin m→ℝ) :
    actualMixedTail m A (actualEuclideanCutoff L hL) D E x y=
      L⁻¹ • actualMixedTail m A (actualEuclideanCutoff 1 (by norm_num)) D E x (L⁻¹ • y) := by
  unfold actualMixedTail
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [(actual_transverse_cutoff_scale m L hL y).2 b,mul_assoc,mul_smul]

def actualTransverseLowerU (m r : ℕ) (hr : r≤m) (ε p L : ℝ) (hε : 0<ε) (hL : 0<L) :=
  actualMixedPrimitive m (actualPlanarScalarU ε p hε) (actualEuclideanCutoff L hL)
    (actualExteriorBasis (actualTransverseDegreeSet m r hr))

def actualTransverseLowerV (m r : ℕ) (hr : r≤m) (ε p L : ℝ) (hε : 0<ε) (hL : 0<L) :=
  actualMixedPrimitive m (actualPlanarScalarV ε p hε) (actualEuclideanCutoff L hL)
    (actualExteriorBasis (insert (Fin.castAdd m 0) (insert (Fin.castAdd m 1) (actualTransverseDegreeSet m r hr))))

theorem actual_transverse_lower_fields (m r : ℕ) (hr : r≤m) (ε p L : ℝ) (hε : 0<ε) (hL : 0<L)
    (x : Fin (2+m)→ℝ) :
    let W := actualTransverseDegreeSet m r hr
    let i := Fin.castAdd m (0:Fin 2)
    let j := Fin.castAdd m (1:Fin 2)
    let A := actualPlanarScalarU ε p hε
    let B := actualPlanarScalarV ε p hε
    let η := actualEuclideanCutoff (d:=Fin m) 1 (by norm_num)
    let xy := actualMixedHead m x
    let z := actualMixedPlane m x
    let y := L⁻¹ • actualMixedTransverse m x
    actualEuclideanExteriorContinuous actualExteriorWedge (actualTransverseLowerU m r hr ε p L hε hL) x=
      η.value y • actualTransverseEmbed i j W (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) z)+
        L⁻¹ • actualMixedTail m A η actualExteriorWedge (actualExteriorBasis W) xy y ∧
    actualEuclideanExteriorContinuous (fun a=>(actualExteriorWedge a).adjoint)
      (actualTransverseLowerV m r hr ε p L hε hL) x=
      η.value y • actualTransverseEmbed i j W (actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) z)+
        L⁻¹ • actualMixedTail m B η (fun a=>(actualExteriorWedge a).adjoint)
          (actualExteriorBasis (insert i (insert j W))) xy y := by
  dsimp only
  let W := actualTransverseDegreeSet m r hr
  let i := Fin.castAdd m (0:Fin 2)
  let j := Fin.castAdd m (1:Fin 2)
  have hh := actual_transverse_degree_planes m r hr
  dsimp only at hh
  obtain ⟨hi,hW,_,_,_⟩ := hh
  obtain ⟨hwi,hwj,hci,hcj⟩ := actual_transverse_wedge_contr i j W hi hW
  constructor
  · unfold actualTransverseLowerU
    rw [actual_mixed_exterior_decomposition,actual_mixed_tail_scale,(actual_transverse_cutoff_scale m L hL _).1,Fin.sum_univ_two]
    rw [hwi,hwj]
    rfl
  · unfold actualTransverseLowerV
    rw [actual_mixed_exterior_decomposition,actual_mixed_tail_scale,(actual_transverse_cutoff_scale m L hL _).1,Fin.sum_univ_two]
    rw [hci,hcj]
    congr 1
    congr 1
    change (actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) (actualMixedPlane m x)).2 • actualExteriorBasis (insert j W)+
      (-(actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) (actualMixedPlane m x)).1) •
        (-actualExteriorBasis (insert i W))=_
    rw [neg_smul,smul_neg,neg_neg]
    unfold actualTransverseEmbed
    abel

#print axioms IwaniecMartin.actual_mixed_exterior_decomposition
#print axioms IwaniecMartin.actual_transverse_cutoff_scale
#print axioms IwaniecMartin.actual_mixed_tail_scale
#print axioms IwaniecMartin.actual_transverse_lower_fields
end IwaniecMartin
