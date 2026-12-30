import IwaniecActualSchwartzCoordinateDecay
import IwaniecActualLpSharpOperator
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace BigOperators ENNReal
namespace IwaniecMartin
variable {d U : Type*} [Fintype d] [DecidableEq d] [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem actual_C1Test_eq_of_value (F G : ActualEuclideanC1Test d U) (h : F.value=G.value) : F=G := by
  cases F with
  | mk F jF hF =>
    cases G with
    | mk G jG hG =>
      change F=G at h
      subst G
      have hj : jF=jG := by
        funext i
        ext x
        exact HasDerivAt.unique (hF x i) (hG x i)
      subst jG
      rfl

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

def actualSchwartzHodgeF (f : S) : S := actualSchwartzExterior (fun i=>-(actualComplexExteriorWedge i).adjoint) f

def actualSchwartzHodgeG (f : S) : S := actualSchwartzExterior (fun i=>-actualComplexExteriorWedge i) f

def actualSchwartzHodgeX (f : S) : S := actualSchwartzExterior actualComplexExteriorWedge (actualSchwartzHodgeF f)

def actualSchwartzHodgeY (f : S) : S := actualSchwartzExterior (fun i=>(actualComplexExteriorWedge i).adjoint) (actualSchwartzHodgeG f)

theorem actual_schwartz_hodge_exact_primitive (f : S) :
    actualCARExactPrimitive actualComplexRealWedge (actualSchwartzC2Potential f)=
      actualSchwartzC1Test (actualSchwartzHodgeF f) := by
  apply actual_C1Test_eq_of_value
  apply ContinuousMap.ext
  intro x
  change actualEuclideanExteriorContinuous (fun j=>-(actualComplexRealWedge j).adjoint)
    (actualSchwartzC1Test f) x=actualCoordinateSchwartz (actualSchwartzHodgeF f) x
  rw [actualSchwartzHodgeF,actual_schwartz_coordinate_exterior]
  simp_rw [actual_complex_real_wedge_adjoint]
  rfl

theorem actual_schwartz_hodge_coexact_primitive (f : S) :
    actualCARCoexactPrimitive actualComplexRealWedge (actualSchwartzC2Potential f)=
      actualSchwartzC1Test (actualSchwartzHodgeG f) := by
  apply actual_C1Test_eq_of_value
  apply ContinuousMap.ext
  intro x
  change actualEuclideanExteriorContinuous (fun j=>-actualComplexRealWedge j)
    (actualSchwartzC1Test f) x=actualCoordinateSchwartz (actualSchwartzHodgeG f) x
  rw [actualSchwartzHodgeG,actual_schwartz_coordinate_exterior]
  rfl

theorem actual_schwartz_hodge_X (f : S) (x : I→ℝ) :
    actualEuclideanExteriorContinuous actualComplexRealWedge
      (actualCARExactPrimitive actualComplexRealWedge (actualSchwartzC2Potential f)) x =
      actualCoordinateSchwartz (actualSchwartzHodgeX f) x := by
  rw [actual_schwartz_hodge_exact_primitive,actualSchwartzHodgeX,actual_schwartz_coordinate_exterior]
  rfl

theorem actual_schwartz_hodge_Y (f : S) (x : I→ℝ) :
    actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint)
      (actualCARCoexactPrimitive actualComplexRealWedge (actualSchwartzC2Potential f)) x =
      actualCoordinateSchwartz (actualSchwartzHodgeY f) x := by
  rw [actual_schwartz_hodge_coexact_primitive,actualSchwartzHodgeY,actual_schwartz_coordinate_exterior]
  simp_rw [actual_complex_real_wedge_adjoint]

#print axioms IwaniecMartin.actual_C1Test_eq_of_value
#print axioms IwaniecMartin.actual_schwartz_hodge_exact_primitive
#print axioms IwaniecMartin.actual_schwartz_hodge_coexact_primitive
#print axioms IwaniecMartin.actual_schwartz_hodge_X
#print axioms IwaniecMartin.actual_schwartz_hodge_Y
end IwaniecMartin
