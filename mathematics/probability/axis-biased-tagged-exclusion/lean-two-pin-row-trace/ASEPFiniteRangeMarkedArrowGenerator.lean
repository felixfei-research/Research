import ASEPFiniteRangeMarkedCountUpdates
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeMarkedArrowSum (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (η:ASEPFiniteRangeMarkedState D):ℂ:=
  ∑z∈D,(p z:ℂ)*((∑x∈S z,F (asepFiniteRangeMarkedArrowUpdate D (z,some x) η))+F (asepFiniteRangeMarkedArrowUpdate D (z,none) η))

theorem asepFiniteRangeMarkedArrowSumBound (D:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ) (hM:∀η,‖F η‖≤M) (η:ASEPFiniteRangeMarkedState D):
    ‖asepFiniteRangeMarkedArrowSum D p S F η‖≤asepFiniteRangeFiniteArrowRate D p S*M:=by
  unfold asepFiniteRangeMarkedArrowSum asepFiniteRangeFiniteArrowRate
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
  calc
    _≤p i*(‖∑x∈S i,F (asepFiniteRangeMarkedArrowUpdate D (i,some x) η)‖+‖F (asepFiniteRangeMarkedArrowUpdate D (i,none) η)‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (hp i)
    _≤p i*((∑x∈S i,‖F (asepFiniteRangeMarkedArrowUpdate D (i,some x) η)‖)+M):=
      mul_le_mul_of_nonneg_left (add_le_add (norm_sum_le _ _) (hM _)) (hp i)
    _≤p i*((∑x∈S i,M)+M):=mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum (fun x hx=>hM _)) _) (hp i)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul];push_cast;ring

#print axioms asepFiniteRangeMarkedArrowSum
#print axioms asepFiniteRangeMarkedArrowSumBound
end
end ASEPTwoPin
