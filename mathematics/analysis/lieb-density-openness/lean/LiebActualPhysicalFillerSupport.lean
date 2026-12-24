import LiebActualCountableFillerDensityAssembly

/-! Original thin-tube support is a literal support statement for
the normalized Cartesian determinant and the countable signed
scalar filler. The physical radius uses the Euclidean norm via
WithLp, not the sup norm used in coordinate elaboration. -/
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)

def actualPhysicalConfigRadius (x : X) :=
  radius (fun i : Fin (N+1)=>(WithLp.toLp 2 (x i) : Position (d+1)))

theorem actual_cartesian_Harriman_zero_if_column_zero
    (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ) (x : X) (i : Fin (N+1)) (hi : f (x i)=0) :
    actualCartesianNormalizedHarriman a m N f x=0 := by
  unfold actualCartesianNormalizedHarriman rawSlater
  let A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
    Matrix.of (fun k j=>actualCartesianHarrimanOrbital a m (N+1) f k (x j))
  have hCol (k) : A k i=0 := by
    change actualCartesianHarrimanOrbital a m (N+1) f k (x i)=0
    rw [actual_Cartesian_Harriman_orbital_product,hi,Complex.ofReal_zero,mul_zero]
  have hDet : A.det=0 := by
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    have hProd : (∏ j,A (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (hCol (σ i))
    rw [hProd,mul_zero]
  change harrimanSlaterScale m N*A.det=0
  rw [hDet,mul_zero]

theorem actual_cartesian_Harriman_thin_tube
    (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ) (z : Position (d+1)) (ell : ℝ) (hell : 0<ell)
    (hSupp : ∀ x,ell/(2*Real.sqrt ((N+1:ℕ):ℝ))<‖(WithLp.toLp 2 x : Position (d+1))-z‖→f x=0)
    (x : X) (hR : ell<actualPhysicalConfigRadius x) :
    actualCartesianNormalizedHarriman a m N f x=0 := by
  let X' : Config (d+1) (N+1) := fun i=>WithLp.toLp 2 (x i)
  have hNo : ¬∀ i,‖X' i-z‖≤ell/(2*Real.sqrt ((N+1:ℕ):ℝ)) := by
    intro h
    exact hR.not_ge (actual_common_ball_configuration_tube (by omega) X' z ell hell h)
  push_neg at hNo
  obtain ⟨i,hi⟩ := hNo
  exact actual_cartesian_Harriman_zero_if_column_zero a m f x i (hSupp _ hi)

theorem actual_countable_Harriman_signed_filler_thin_tube
    (H : ℕ→Option (ActualHarrimanPhysicalInput d)) (z : ℕ→Position (d+1))
    (ell : ℝ) (hell : 0<ell)
    (hSupp : ∀ k (A : ActualHarrimanPhysicalInput d),H k=some A→
      ∀ x,ell/(2*Real.sqrt ((N+1:ℕ):ℝ))<‖(WithLp.toLp 2 x : Position (d+1))-z k‖→A.f x=0)
    (x : X) (hR : ell<actualPhysicalConfigRadius x) :
    actualParticleChamberSign N d x*actualCountableRoot (fun k=>(actualHarrimanPhysicalConfigOption N (H k)).value) x=0 := by
  have hZero (k : ℕ) : (actualHarrimanPhysicalConfigOption N (H k)).value x=0 := by
    cases h:H k with
    | none => rfl
    | some A =>
      change (actualCartesianNormalizedHarriman A.a A.m N A.f x).re=0
      rw [actual_cartesian_Harriman_thin_tube A.a A.m A.f (z k) ell hell (hSupp k A h) x hR,Complex.zero_re]
  simp [actualCountableRoot,hZero]

#print axioms actual_cartesian_Harriman_zero_if_column_zero
#print axioms actual_cartesian_Harriman_thin_tube
#print axioms actual_countable_Harriman_signed_filler_thin_tube
end LiebFiniteSpinSewing
