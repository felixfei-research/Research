import IwaniecActualSchwartzHodgePrimitives
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

theorem actual_schwartz_coordinate_power_integral (f : S) (p : ℝ) :
    (∫ x:I→ℝ,‖actualCoordinateSchwartz f x‖^p)=∫ x:V,‖f x‖^p := by
  let e := EuclideanSpace.measurableEquiv I
  have hMP := EuclideanSpace.volume_preserving_measurableEquiv I
  have h := hMP.integral_comp e.measurableEmbedding (fun x:I→ℝ=>‖actualCoordinateSchwartz f x‖^p)
  exact h.symm

theorem actual_schwartz_hodge_upper (f : S) (p : ℝ) (hp : 2<p) :
    (∫ x:V,‖actualSchwartzHodgeX f x-actualSchwartzHodgeY f x‖^p)^(1/p)≤
      (p-1)*(∫ x:V,‖actualSchwartzNegativeLaplacian (EuclideanSpace.basisFun I ℝ) f x‖^p)^(1/p) := by
  obtain ⟨C,hC,hF⟩:=actual_schwartz_coordinate_decay (actualSchwartzHodgeF f) n
  obtain ⟨E,hE,hG⟩:=actual_schwartz_coordinate_decay (actualSchwartzHodgeG f) n
  obtain ⟨D,hD,hX⟩:=actual_schwartz_coordinate_decay (actualSchwartzHodgeX f) (n+1)
  obtain ⟨H,hH,hY⟩:=actual_schwartz_coordinate_decay (actualSchwartzHodgeY f) (n+1)
  let P := actualSchwartzC2Potential f
  have hExp : (1:ℝ)-((n+1:ℕ):ℝ)=-(n:ℝ) := by push_cast; ring
  have hF' : ∀ x:I→ℝ,1≤‖x‖→‖(actualCARExactPrimitive actualComplexRealWedge P).value x‖≤C*‖x‖^(1-((n+1:ℕ):ℝ)) := by
    intro x hx
    rw [hExp,actual_schwartz_hodge_exact_primitive]
    exact hF x hx
  have hG' : ∀ x:I→ℝ,1≤‖x‖→‖(actualCARCoexactPrimitive actualComplexRealWedge P).value x‖≤E*‖x‖^(1-((n+1:ℕ):ℝ)) := by
    intro x hx
    rw [hExp,actual_schwartz_hodge_coexact_primitive]
    exact hG x hx
  have hX' : ∀ x:I→ℝ,1≤‖x‖→‖actualEuclideanExteriorContinuous actualComplexRealWedge (actualCARExactPrimitive actualComplexRealWedge P) x‖≤D*‖x‖^(-((n+1:ℕ):ℝ)) := by
    intro x hx
    rw [actual_schwartz_hodge_X]
    exact hX x hx
  have hY' : ∀ x:I→ℝ,1≤‖x‖→‖actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint) (actualCARCoexactPrimitive actualComplexRealWedge P) x‖≤H*‖x‖^(-((n+1:ℕ):ℝ)) := by
    intro x hx
    rw [actual_schwartz_hodge_Y]
    exact hY x hx
  have h := literal_complex_euclidean_Hodge_potential_sharp_upper P 1 C E D H p le_rfl hC hE hD hH hp hF' hG' hX' hY'
  change (∫ x:I→ℝ, ‖actualEuclideanExteriorContinuous actualComplexRealWedge (actualCARExactPrimitive actualComplexRealWedge (actualSchwartzC2Potential f)) x - actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint) (actualCARCoexactPrimitive actualComplexRealWedge (actualSchwartzC2Potential f)) x‖^p)^(1/p) ≤ (p-1)*(∫ x:I→ℝ, ‖actualCARNegativeLaplacian (actualSchwartzC2Potential f) x‖^p)^(1/p) at h
  simp_rw [actual_schwartz_hodge_X,actual_schwartz_hodge_Y] at h
  have hL (x:I→ℝ) : actualCARNegativeLaplacian (actualSchwartzC2Potential f) x=actualCoordinateSchwartz (actualSchwartzNegativeLaplacian (EuclideanSpace.basisFun I ℝ) f) x :=
    actual_schwartz_coordinate_laplacian f x
  simp_rw [hL] at h
  change (∫ x:I→ℝ,‖actualCoordinateSchwartz (actualSchwartzHodgeX f-actualSchwartzHodgeY f) x‖^p)^(1/p)≤_ at h
  rw [actual_schwartz_coordinate_power_integral,actual_schwartz_coordinate_power_integral] at h
  exact h

#print axioms IwaniecMartin.actual_schwartz_coordinate_power_integral
#print axioms IwaniecMartin.actual_schwartz_hodge_upper
end IwaniecMartin
