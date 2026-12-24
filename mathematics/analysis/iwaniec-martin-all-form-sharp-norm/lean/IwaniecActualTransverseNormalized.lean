import IwaniecActualTransversePowerLimit

/-! Continuous fixed-support normalized plane and transverse fields.
The whole physical field at dilation L is exactly P(x,y/L)+L⁻¹ Q(x,y/L). -/
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

theorem actual_transverse_embed_smul (i j : Fin (2+m)) (W : Finset (Fin (2+m))) (c : ℝ) (z : ℝ×ℝ) :
    actualTransverseEmbed i j W (c • z)=c • actualTransverseEmbed i j W z := by
  simp [actualTransverseEmbed,smul_add,smul_smul]

theorem actual_transverse_embed_continuous (i j : Fin (2+m)) (W : Finset (Fin (2+m))) :
    Continuous (actualTransverseEmbed i j W) :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

theorem actual_mixed_tail_continuous (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ)
    (D : Fin (2+m)→ActualExteriorSpace (Fin (2+m))→L[ℝ]ActualExteriorSpace (Fin (2+m)))
    (E : ActualExteriorSpace (Fin (2+m))) :
    Continuous (fun z : (Fin 2→ℝ)×(Fin m→ℝ)=>actualMixedTail m A B D E z.1 z.2) := by
  unfold actualMixedTail
  exact continuous_finset_sum _ fun b _=>(((B.jet b).continuous.comp continuous_snd).mul
    (A.value.continuous.comp continuous_fst)).smul continuous_const

theorem actual_mixed_tail_zero (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ)
    (D : Fin (2+m)→ActualExteriorSpace (Fin (2+m))→L[ℝ]ActualExteriorSpace (Fin (2+m)))
    (E : ActualExteriorSpace (Fin (2+m))) (x : Fin 2→ℝ) (y : Fin m→ℝ)
    (hz : A.value x=0∨∀ j,B.jet j y=0) :
    actualMixedTail m A B D E x y=0 := by
  unfold actualMixedTail
  apply Finset.sum_eq_zero
  intro j _
  rcases hz with h|h
  · rw [h,mul_zero,zero_smul]
  · rw [h j,zero_mul,zero_smul]

def actualMixedMain (m r : ℕ) (hr : r≤m) (ε p s : ℝ) (hε : 0<ε)
    (z : (Fin 2→ℝ)×(Fin m→ℝ)) : ActualExteriorSpace (Fin (2+m)) :=
  let W := actualTransverseDegreeSet m r hr
  let i := Fin.castAdd m (0:Fin 2)
  let j := Fin.castAdd m (1:Fin 2)
  let xy := actualPlanarCoordinates z.1
  (actualEuclideanCutoff 1 (by norm_num)).value z.2 • actualTransverseEmbed i j W
    (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) xy+
      s • actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) xy)

def actualMixedError (m r : ℕ) (hr : r≤m) (ε p s : ℝ) (hε : 0<ε)
    (z : (Fin 2→ℝ)×(Fin m→ℝ)) : ActualExteriorSpace (Fin (2+m)) :=
  let W := actualTransverseDegreeSet m r hr
  let i := Fin.castAdd m (0:Fin 2)
  let j := Fin.castAdd m (1:Fin 2)
  let η := actualEuclideanCutoff (d:=Fin m) 1 (by norm_num)
  actualMixedTail m (actualPlanarScalarU ε p hε) η actualExteriorWedge (actualExteriorBasis W) z.1 z.2+
    s • actualMixedTail m (actualPlanarScalarV ε p hε) η (fun a=>(actualExteriorWedge a).adjoint)
      (actualExteriorBasis (insert i (insert j W))) z.1 z.2

theorem actual_mixed_normalized_field (m r : ℕ) (hr : r≤m) (ε p s L : ℝ)
    (hε : 0<ε) (hL : 0<L) (x : Fin (2+m)→ℝ) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge (actualTransverseLowerU m r hr ε p L hε hL)
    let Y := actualEuclideanExteriorContinuous (fun a=>(actualExteriorWedge a).adjoint)
      (actualTransverseLowerV m r hr ε p L hε hL)
    let z := (actualMixedHead m x,L⁻¹ • actualMixedTransverse m x)
    X x+s • Y x=actualMixedMain m r hr ε p s hε z+L⁻¹ • actualMixedError m r hr ε p s hε z := by
  dsimp only
  obtain ⟨hX,hY⟩ := actual_transverse_lower_fields m r hr ε p L hε hL x
  dsimp only at hX hY
  rw [hX,hY]
  unfold actualMixedMain actualMixedError
  simp only [actual_mixed_head_planar,actual_transverse_embed_add,actual_transverse_embed_smul,smul_add,smul_smul]
  rw [mul_comm s ((actualEuclideanCutoff (d:=Fin m) 1 (by norm_num)).value (L⁻¹ • actualMixedTransverse m x)),
    mul_comm s L⁻¹]
  abel

theorem actual_mixed_normalized_continuity (m r : ℕ) (hr : r≤m) (ε p s : ℝ) (hε : 0<ε) :
    Continuous (actualMixedMain m r hr ε p s hε) ∧ Continuous (actualMixedError m r hr ε p s hε) := by
  obtain ⟨_,_,hX,hY⟩ := actual_lower_planar_continuity ε p hε
  have hC : Continuous (fun z : (Fin 2→ℝ)×(Fin m→ℝ)=>actualPlanarCoordinates z.1) :=
    actual_planar_coordinates_continuous.comp continuous_fst
  constructor
  · unfold actualMixedMain
    exact (((actualEuclideanCutoff (d:=Fin m) 1 (by norm_num)).value.continuous).comp continuous_snd).smul
      ((actual_transverse_embed_continuous _ _ _).comp ((hX.comp hC).add (continuous_const.smul (hY.comp hC))))
  · unfold actualMixedError
    exact (actual_mixed_tail_continuous _ _ _ _ _).add (continuous_const.smul (actual_mixed_tail_continuous _ _ _ _ _))

def actualMixedFixedK (m : ℕ) : Set ((Fin 2→ℝ)×(Fin m→ℝ)) :=
  Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 2

theorem actual_mixed_fixed_compact (m : ℕ) : IsCompact (actualMixedFixedK m) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

theorem actual_mixed_normalized_zero (m r : ℕ) (hr : r≤m) (ε p s : ℝ) (hε : 0<ε)
    (z : (Fin 2→ℝ)×(Fin m→ℝ)) (hz : z∉actualMixedFixedK m) :
    actualMixedMain m r hr ε p s hε z=0 ∧ actualMixedError m r hr ε p s hε z=0 := by
  have hCase : (∃ j : Fin 2,2≤|z.1 j|)∨(∃ j : Fin m,2≤|z.2 j|) := by
    have hn : ¬(‖z.1‖≤2 ∧ ‖z.2‖≤2) := by
      simpa [actualMixedFixedK,Metric.mem_closedBall,dist_zero_right] using hz
    rw [not_and_or] at hn
    rcases hn with h|h
    · left
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
      push_neg at h
      obtain ⟨j,hj⟩ := h
      exact ⟨j,by simpa [Real.norm_eq_abs] using hj.le⟩
    · right
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
      push_neg at h
      obtain ⟨j,hj⟩ := h
      exact ⟨j,by simpa [Real.norm_eq_abs] using hj.le⟩
  rcases hCase with h|h
  · obtain ⟨k,hk⟩ := h
    have hR := hk.trans (actual_planar_coordinate_radius_bound z.1 k)
    obtain ⟨hU,hV,hX,hY⟩ := actual_lower_planar_zeros ε p hε _ (Or.inr hR)
    constructor
    · simp [actualMixedMain,hX,hY,actualTransverseEmbed]
    · have hu : (actualPlanarScalarU ε p hε).value z.1=0 := hU
      have hv : (actualPlanarScalarV ε p hε).value z.1=0 := hV
      simp [actualMixedError,actualMixedTail,hu,hv]
  · have hv : (actualEuclideanCutoff (d:=Fin m) 1 (by norm_num)).value z.2=0 := by
      exact actual_euclidean_cutoff_support (d:=Fin m) 1 (by norm_num) z.2 (by simpa using h)
    have hj (j : Fin m) : (actualEuclideanCutoff (d:=Fin m) 1 (by norm_num)).jet j z.2=0 := by
      exact actual_euclidean_cutoff_jet_support (d:=Fin m) 1 (by norm_num) j z.2 (by simpa using h)
    constructor
    · simp [actualMixedMain,hv]
    · simp [actualMixedError,actualMixedTail,hj]

#print axioms IwaniecMartin.actual_mixed_tail_continuous
#print axioms IwaniecMartin.actual_mixed_tail_zero
#print axioms IwaniecMartin.actual_mixed_normalized_field
#print axioms IwaniecMartin.actual_mixed_normalized_continuity
#print axioms IwaniecMartin.actual_mixed_fixed_compact
#print axioms IwaniecMartin.actual_mixed_normalized_zero
end IwaniecMartin
