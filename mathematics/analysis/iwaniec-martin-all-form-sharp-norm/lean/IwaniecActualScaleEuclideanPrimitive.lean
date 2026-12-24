import IwaniecActualFundamentalCubeIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Rescaling an arbitrary compactly supported Euclidean primitive
into a fundamental cube correctly preserves its actual exterior
derivative under the compensating inverse factor on the primitive. -/
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def actualScaleEuclideanTest (F : ActualEuclideanC1Test d U) (L : ℝ) (hL : 0<L) :
    ActualEuclideanC1Test d U where
  value := ⟨fun x=>L⁻¹ • F.value (L • x),continuous_const.smul (F.value.continuous.comp (continuous_const.smul continuous_id))⟩
  jet j := ⟨fun x=>F.jet j (L • x),(F.jet j).continuous.comp (continuous_const.smul continuous_id)⟩
  derivative x j := by
    let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
    have hh := (hasDerivAt_id (0:ℝ)).const_mul L
    have hD : HasDerivAt (fun t : ℝ=>F.value (L • x+t • e)) (F.jet j (L • x))
        (L*0) := by simpa only [mul_zero] using F.derivative (L • x) j
    have h := (hD.scomp 0 hh).const_smul L⁻¹
    have h' : L⁻¹ • (L • F.jet j (L • x))=F.jet j (L • x) := by rw [smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
    rw [mul_one,h'] at h
    convert h using 1
    funext t
    change L⁻¹ • F.value (L • (x+t • e))=L⁻¹ • F.value (L • x+(L*t) • e)
    rw [smul_add,smul_smul]

theorem actual_scaled_primitive_support (F : ActualEuclideanC1Test d U) (L c : ℝ) (hL : 0<L)
    (hV : ActualCubeSupport c F.value) (hJ : ∀ j,ActualCubeSupport c (F.jet j)) :
    ActualCubeSupport (c/L) (actualScaleEuclideanTest F L hL).value ∧
      ∀ j,ActualCubeSupport (c/L) ((actualScaleEuclideanTest F L hL).jet j) := by
  have ha (x : d→ℝ) (hx : ∃ j,c/L≤|x j|) : ∃ j,c≤|(L • x) j| := by
    obtain ⟨j,hj⟩ := hx
    refine ⟨j,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hL.le]
    exact (div_le_iff₀ hL).mp hj |>.trans_eq (mul_comm _ _)
  constructor
  · intro x hx
    change L⁻¹ • F.value (L • x)=0
    rw [hV _ (ha x hx),smul_zero]
  · intro j x hx
    exact hJ j _ (ha x hx)

def actualEuclideanExteriorContinuous (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U) :
    C(d→ℝ,U) :=
  ⟨fun x=>∑ j,B j (F.jet j x),continuous_finset_sum _ (fun j _=>(B j).continuous.comp (F.jet j).continuous)⟩

theorem actual_euclidean_exterior_scaled (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U)
    (L : ℝ) (hL : 0<L) (x : d→ℝ) :
    actualEuclideanExteriorContinuous B (actualScaleEuclideanTest F L hL) x=
      actualEuclideanExteriorContinuous B F (L • x) := rfl

theorem actual_euclidean_exterior_support (B : d→U→L[ℝ]U) (F : ActualEuclideanC1Test d U)
    (c : ℝ) (hJ : ∀ j,ActualCubeSupport c (F.jet j)) :
    ActualCubeSupport c (actualEuclideanExteriorContinuous B F) := by
  intro x hx
  change ∑ j,B j (F.jet j x)=0
  simp only [hJ _ x hx,map_zero,Finset.sum_const_zero]

theorem actual_periodized_exterior_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : Fin (n+1)→V→L[ℝ]V) (F : ActualEuclideanC1Test (Fin (n+1)) V)
    (c : ℝ) (hc : c<1/2) (hV : ActualCubeSupport c F.value)
    (hJ : ∀ j,ActualCubeSupport c (F.jet j)) (q : ActualTorus (Fin (n+1))) :
    actualExteriorContinuous B (actualPeriodizedC1 F c hc hV hJ) q=
      actualPeriodize (actualEuclideanExteriorContinuous B F) q := rfl

#print axioms IwaniecMartin.actualScaleEuclideanTest
#print axioms IwaniecMartin.actual_scaled_primitive_support
#print axioms IwaniecMartin.actual_euclidean_exterior_scaled
#print axioms IwaniecMartin.actual_periodized_exterior_eq
end IwaniecMartin
