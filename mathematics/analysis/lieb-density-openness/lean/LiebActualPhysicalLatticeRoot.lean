import LiebActualPhysicalRootMultiply

/-! Concrete integer lattice enumeration and actual Cartesian jets,
transported from the Euclidean smooth partition. The localized
roots are genuine strong compact-C1 approximable fields. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "L" => (Fin (d+1)→ℤ)

def actualLatticeEnumeration (d : ℕ) : ℕ ≃ (Fin (d+1)→ℤ) := by
  letI : Infinite (Fin (d+1)→ℤ) := Infinite.of_injective (fun n : ℤ=>fun _ : Fin (d+1)=>n) (by
    intro a b h
    exact congrFun h 0)
  exact Classical.choice nonempty_equiv_of_countable

def actualCartesianEuclidean (d : ℕ) : (Fin (d+1)→ℝ) ≃L[ℝ] Position (d+1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1)=>ℝ)).symm

def actualPhysicalLatticeEta (h : ℝ) (k : ℕ) (x : E) : ℝ :=
  scaledLatticeEta h (actualLatticeEnumeration d k) (actualCartesianEuclidean d x)

def actualPhysicalLatticeEtaJet (h : ℝ) (k : ℕ) (j : Fin (d+1)) (x : E) : ℝ :=
  fderiv ℝ (scaledLatticeEta h (actualLatticeEnumeration d k)) (actualCartesianEuclidean d x) (EuclideanSpace.single j 1)

theorem actual_physical_lattice_partition (h : ℝ) (x : E) :
    (∀ k,0≤actualPhysicalLatticeEta h k x ∧ actualPhysicalLatticeEta h k x≤1) ∧
      Summable (fun k=>(actualPhysicalLatticeEta h k x)^2) ∧
      (∑' k,(actualPhysicalLatticeEta h k x)^2)=1 := by
  let y := actualCartesianEuclidean d x
  have hP := actual_scaled_lattice_partition h y
  refine ⟨fun k=>⟨hP.1 _,actual_scaled_lattice_eta_le_one h y _⟩,?_,?_⟩
  · exact ((actualLatticeEnumeration d).summable_iff (f:=fun z=>(scaledLatticeEta h z y)^2)).mpr hP.2.1
  · change (∑' k,(scaledLatticeEta h (actualLatticeEnumeration d k) y)^2)=1
    rw [(actualLatticeEnumeration d).tsum_eq (fun z=>(scaledLatticeEta h z y)^2),hP.2.2]

theorem actual_physical_lattice_eta_smooth (h : ℝ) (k : ℕ) :
    Continuous (actualPhysicalLatticeEta (d:=d) h k) ∧
      (∀ j,Continuous (actualPhysicalLatticeEtaJet (d:=d) h k j)) ∧
      ∀ (j : Fin (d+1)) (z : Fin d→ℝ) (t : ℝ),HasDerivAt (fun s=>actualPhysicalLatticeEta h k (j.insertNth s z))
        (actualPhysicalLatticeEtaJet h k j (j.insertNth t z)) t := by
  let e := actualCartesianEuclidean d
  let η := scaledLatticeEta h (actualLatticeEnumeration d k)
  have hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) η :=
    ((actual_smooth_lattice_partition (scaledLatticeCoordinates h (0:Position (d+1)))).1
      (actualLatticeEnumeration d k)).comp (scaledLatticeCoordinates h).contDiff
  refine ⟨hSmooth.continuous.comp e.continuous,fun j=>?_,?_⟩
  · exact ((hSmooth.continuous_fderiv (by norm_num)).comp e.continuous).clm_apply continuous_const
  · intro j z t
    have he := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (actual_retained_coordinate_line_derivative j z t)
    have hEq : e (Pi.single (M:=fun _ : Fin (d+1)=>ℝ) j 1)=EuclideanSpace.single j 1 := rfl
    rw [ContinuousLinearEquiv.coe_coe,hEq] at he
    have hDer := (hSmooth.differentiable (by norm_num) (e (j.insertNth t z))).hasFDerivAt
    exact hDer.comp_hasDerivAt t he

theorem actual_physical_lattice_eta_jet_budget :
    ∃ K : ℝ,0≤K ∧ ∀ h>0,∀ (x : E) (j : Fin (d+1)) (A : Finset ℕ),
      (∑ k∈A,(actualPhysicalLatticeEtaJet h k j x)^2)≤K*h⁻¹^2 := by
  obtain ⟨K,hK,hB⟩ := actual_scaled_lattice_gradient_bound (d+1)
  refine ⟨K,hK,?_⟩
  intro h hh x j A
  let e := actualLatticeEnumeration d
  let y := actualCartesianEuclidean d x
  have hb (k : ℕ) : (actualPhysicalLatticeEtaJet h k j x)^2≤‖fderiv ℝ (scaledLatticeEta h (e k)) y‖^2 := by
    rw [←sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
    rw [←Real.norm_eq_abs]
    have h := (fderiv ℝ (scaledLatticeEta h (e k)) y).le_opNorm (EuclideanSpace.single j (1:ℝ))
    rw [EuclideanSpace.norm_single,norm_one,mul_one] at h
    exact h
  calc
    _ ≤ ∑ k∈A,‖fderiv ℝ (scaledLatticeEta h (e k)) y‖^2 := Finset.sum_le_sum fun k _=>hb k
    _ = ∑ z∈A.map e.toEmbedding,‖fderiv ℝ (scaledLatticeEta h z) y‖^2 := by simp
    _ ≤ K*h⁻¹^2 := hB h hh y _

def actualPhysicalLatticeRoot (F : ActualPhysicalRootApprox d)
    (h : ℝ) (hh : 0<h) (k : ℕ) : ActualPhysicalRootApprox d := by
  let K := Classical.choose (actual_physical_lattice_eta_jet_budget (d:=d))
  have hK := (Classical.choose_spec (actual_physical_lattice_eta_jet_budget (d:=d))).1
  have hBound := (Classical.choose_spec (actual_physical_lattice_eta_jet_budget (d:=d))).2
  let C := Real.sqrt (K*h⁻¹^2)
  have hC : 0≤C := Real.sqrt_nonneg _
  have hB (j : Fin (d+1)) (x : E) : ‖actualPhysicalLatticeEtaJet h k j x‖≤C := by
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    simpa only [Finset.sum_singleton] using hBound h hh x j {k}
  have hM (x : E) : ‖actualPhysicalLatticeEta h k x‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ((actual_physical_lattice_partition h x).1 k).1]
    exact ((actual_physical_lattice_partition h x).1 k).2
  have hS := actual_physical_lattice_eta_smooth (d:=d) h k
  exact F.multiply (actualPhysicalLatticeEta h k) (actualPhysicalLatticeEtaJet h k) hS.1 hS.2.1 hS.2.2
    1 C zero_le_one hC hM hB

theorem actual_physical_lattice_root_value_jet (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : 0<h) (k : ℕ) :
    (actualPhysicalLatticeRoot F h hh k).f=(fun x=>actualPhysicalLatticeEta h k x*F.f x) ∧
      (actualPhysicalLatticeRoot F h hh k).df=(fun j x=>actualPhysicalLatticeEta h k x*F.df j x+
        actualPhysicalLatticeEtaJet h k j x*F.f x) := by
  exact ⟨rfl,rfl⟩

#print axioms actual_physical_lattice_partition
#print axioms actual_physical_lattice_eta_smooth
#print axioms actual_physical_lattice_eta_jet_budget
#print axioms actualPhysicalLatticeRoot
#print axioms actual_physical_lattice_root_value_jet
end LiebFiniteSpinSewing
