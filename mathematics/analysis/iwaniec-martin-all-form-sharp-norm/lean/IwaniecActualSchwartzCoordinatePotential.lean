import IwaniecActualSchwartzMixedPartial
import IwaniecActualSchwartzLaplacian
import IwaniecActualLaplacianPotential
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped SchwartzMap FourierTransform RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d E : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "V" => EuclideanSpace ℝ d
local notation "S" => 𝓢(V,E)

def actualCoordinateSchwartz (f : S) : C(d→ℝ,E) :=
  ⟨fun x=>f (WithLp.toLp 2 x),f.continuous.comp (PiLp.continuous_toLp 2 _)⟩

def actualSchwartzCoordinatePartial (f : S) (i : d) : S :=
  SchwartzMap.pderivCLM ℂ (EuclideanSpace.single i 1) f

theorem actual_schwartz_coordinate_derivative (f : S) (x : d→ℝ) (i : d) :
    HasDerivAt (fun t : ℝ=>actualCoordinateSchwartz f
      (x+t • (Pi.single (M:=fun _ : d=>ℝ) i 1)))
      (actualCoordinateSchwartz (actualSchwartzCoordinatePartial f i) x) 0 := by
  let X : V := WithLp.toLp 2 x
  let e : V := EuclideanSpace.single i 1
  have hpath : ∀ t : ℝ, WithLp.toLp 2 (x+t • (Pi.single (M:=fun _ : d=>ℝ) i 1))=X+t • e := by
    intro t
    apply PiLp.ext
    intro j
    rfl
  have h := f.differentiableAt.hasFDerivAt (x:=X)
  have hlin : HasDerivAt (fun t : ℝ=>X+t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add X
  have h0 : HasFDerivAt f (fderiv ℝ f X) (X+(0:ℝ) • e) := by simpa using h
  have q := h0.comp_hasDerivAt 0 hlin
  simpa [actualCoordinateSchwartz,actualSchwartzCoordinatePartial,SchwartzMap.pderivCLM_apply,hpath,X,e] using q

def actualSchwartzC1Test (f : S) : ActualEuclideanC1Test d E where
  value := actualCoordinateSchwartz f
  jet i := actualCoordinateSchwartz (actualSchwartzCoordinatePartial f i)
  derivative x i := actual_schwartz_coordinate_derivative f x i

def actualSchwartzC2Potential (f : S) : ActualEuclideanC2Potential d E where
  toActualEuclideanC1Test := actualSchwartzC1Test f
  hessian i j := actualCoordinateSchwartz (actualSchwartzCoordinatePartial (actualSchwartzCoordinatePartial f j) i)
  secondDerivative i j x := actual_schwartz_coordinate_derivative (actualSchwartzCoordinatePartial f j) x i
  mixedSymm i j x := by
    change (actualSchwartzCoordinatePartial (actualSchwartzCoordinatePartial f j) i) (WithLp.toLp 2 x)=
      (actualSchwartzCoordinatePartial (actualSchwartzCoordinatePartial f i) j) (WithLp.toLp 2 x)
    rw [actualSchwartzCoordinatePartial,actualSchwartzCoordinatePartial,actualSchwartzCoordinatePartial,actualSchwartzCoordinatePartial,actual_schwartz_mixed_partial]

theorem actual_schwartz_coordinate_laplacian (f : S) (x : d→ℝ) :
    (-∑ i,(actualSchwartzC2Potential f).hessian i i x)=actualCoordinateSchwartz (actualSchwartzNegativeLaplacian (EuclideanSpace.basisFun d ℝ) f) x := by
  change (-∑ i,actualSchwartzCoordinatePartial (actualSchwartzCoordinatePartial f i) i (WithLp.toLp 2 x))= _
  change _=SchwartzMap.delta ℂ E (WithLp.toLp 2 x) (-∑ i,SchwartzMap.pderivCLM ℂ (EuclideanSpace.basisFun d ℝ i) (SchwartzMap.pderivCLM ℂ (EuclideanSpace.basisFun d ℝ i) f))
  rw [map_neg,map_sum]
  simp only [SchwartzMap.delta_apply,EuclideanSpace.basisFun_apply,actualSchwartzCoordinatePartial]

#print axioms IwaniecMartin.actual_schwartz_coordinate_derivative
#print axioms IwaniecMartin.actualSchwartzC2Potential
#print axioms IwaniecMartin.actual_schwartz_coordinate_laplacian
end IwaniecMartin
