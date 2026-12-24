import IwaniecActualComplexExteriorCAR
/-! Complex forms are used with precisely the real part of the Hermitian
inner product, as in the manuscript. The real Hilbert adjoint of each
literal complex wedge is its complex adjoint, so the generic Hilbert
sharp estimate applies to the joint complex coefficient norm directly. -/
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]
local notation "V" => ActualComplexExteriorSpace d
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

def actualComplexRealWedge (i : d) : V→L[ℝ]V :=
  (actualComplexExteriorWedge i).restrictScalars ℝ

theorem actual_complex_real_wedge_adjoint (i : d) :
    (actualComplexRealWedge i).adjoint=((actualComplexExteriorWedge i).adjoint).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  change Complex.re (inner ℂ (actualComplexExteriorWedge i v) u)=
    Complex.re (inner ℂ v ((actualComplexExteriorWedge i).adjoint u))
  rw [ContinuousLinearMap.adjoint_inner_right]

theorem actual_complex_real_CAR (i j : d) (z : V) :
    (actualComplexRealWedge i).adjoint (actualComplexRealWedge j z)+
      actualComplexRealWedge j ((actualComplexRealWedge i).adjoint z)=if i=j then z else 0 := by
  rw [actual_complex_real_wedge_adjoint]
  exact actual_complex_exterior_CAR i j z

theorem actual_complex_real_anticommutation (i j : d) (z : V) :
    actualComplexRealWedge i (actualComplexRealWedge j z)+actualComplexRealWedge j (actualComplexRealWedge i z)=0 :=
  actual_complex_wedge_anticommutation i j z

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I

theorem literal_complex_compact_exterior_primitive_norm
    (F G : ActualEuclideanC1Test I W) (c p : ℝ) (hc : 0≤c) (hp : 2<p)
    (hF : ActualCubeSupport c F.value) (hG : ActualCubeSupport c G.value)
    (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j)) :
    let X := actualEuclideanExteriorContinuous actualComplexRealWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint) G
    (∫ x,‖X x+Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x-Y x‖^p)^(1/p) := by
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩
  exact literal_euclidean_compact_CAR_primitive_norm actualComplexRealWedge actual_complex_real_CAR
    actual_complex_real_anticommutation F G c p hc hp hF hG hFj hGj

#print axioms IwaniecMartin.actual_complex_real_wedge_adjoint
#print axioms IwaniecMartin.actual_complex_real_CAR
#print axioms IwaniecMartin.actual_complex_real_anticommutation
#print axioms IwaniecMartin.literal_complex_compact_exterior_primitive_norm
end IwaniecMartin
