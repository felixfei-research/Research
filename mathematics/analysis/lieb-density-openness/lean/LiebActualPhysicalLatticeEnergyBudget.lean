import LiebActualPhysicalLatticeRoot

/-! The actual cutoffs and root jets give the whole countable
localized kinetic budget, with the original inverse-square
localization cost, not an assumed summability. -/
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)

theorem actual_physical_lattice_finite_root_mass (F : ActualPhysicalRootApprox d)
    (h : ℝ) (hh : 0<h) (A : Finset ℕ) :
    (∑ k∈A,∫ x,((actualPhysicalLatticeRoot F h hh k).f x)^2)≤∫ x,(F.f x)^2 := by
  let R := fun k=>actualPhysicalLatticeRoot F h hh k
  have hI (k) := (memLp_two_iff_integrable_sq (R k).fMem.aestronglyMeasurable).mp (R k).fMem
  have hF := (memLp_two_iff_integrable_sq F.fMem.aestronglyMeasurable).mp F.fMem
  rw [←integral_finset_sum A (fun k _=>hI k)]
  apply integral_mono (integrable_finset_sum A (fun k _=>hI k)) hF
  intro x
  have he (k : ℕ) := (actual_physical_lattice_root_value_jet F h hh k).1
  change (∑ k∈A,((actualPhysicalLatticeRoot F h hh k).f x)^2)≤(F.f x)^2
  simp_rw [he,mul_pow,←Finset.sum_mul]
  have hP := (actual_physical_lattice_partition h x).2
  have hB : (∑ k∈A,(actualPhysicalLatticeEta h k x)^2)≤1 := by
    rw [←hP.2]
    exact hP.1.sum_le_tsum A (fun _ _=>sq_nonneg _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (sq_nonneg (F.f x))

theorem actual_physical_lattice_root_gradient_budget (d : ℕ) :
    ∃ K : ℝ,0≤K ∧ ∀ (F : ActualPhysicalRootApprox d),∀ (h : ℝ) (hh : 0<h),∀ (j : Fin (d+1)) (A : Finset ℕ),
      (∑ k∈A,∫ x,((actualPhysicalLatticeRoot F h hh k).df j x)^2)≤
        2*(∫ x,(F.df j x)^2)+(2*K*h⁻¹^2)*(∫ x,(F.f x)^2) := by
  obtain ⟨K,hK,hB⟩ := actual_physical_lattice_eta_jet_budget (d:=d)
  refine ⟨K,hK,?_⟩
  intro F h hh j A
  let R := fun k=>actualPhysicalLatticeRoot F h hh k
  have hI (k) := (memLp_two_iff_integrable_sq ((R k).dfMem j).aestronglyMeasurable).mp ((R k).dfMem j)
  have hF := (memLp_two_iff_integrable_sq F.fMem.aestronglyMeasurable).mp F.fMem
  have hDF := (memLp_two_iff_integrable_sq (F.dfMem j).aestronglyMeasurable).mp (F.dfMem j)
  rw [←integral_finset_sum A (fun k _=>hI k),←integral_const_mul,←integral_const_mul,
    ←integral_add (hDF.const_mul 2) (hF.const_mul (2*K*h⁻¹^2))]
  apply integral_mono (integrable_finset_sum A (fun k _=>hI k)) ((hDF.const_mul 2).add (hF.const_mul _))
  intro x
  let u := F.df j x
  let v := F.f x
  let a := fun k=>actualPhysicalLatticeEta h k x
  let b := fun k=>actualPhysicalLatticeEtaJet h k j x
  have hP := (actual_physical_lattice_partition h x).2
  have ha : (∑ k∈A,(a k)^2)≤1 := by rw [←hP.2]; exact hP.1.sum_le_tsum A (fun _ _=>sq_nonneg _)
  have hb := hB h hh x j A
  have hEach (k : ℕ) : ((R k).df j x)^2≤2*(a k)^2*u^2+2*(b k)^2*v^2 := by
    rw [(actual_physical_lattice_root_value_jet F h hh k).2]
    change (a k*u+b k*v)^2≤_
    nlinarith [sq_nonneg (a k*u-b k*v)]
  calc
    _ ≤ ∑ k∈A,(2*(a k)^2*u^2+2*(b k)^2*v^2) := Finset.sum_le_sum fun k _=>hEach k
    _ = 2*(∑ k∈A,(a k)^2)*u^2+2*(∑ k∈A,(b k)^2)*v^2 := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    _ ≤ 2*u^2+(2*K*h⁻¹^2)*v^2 := by
      change (∑ k∈A,(b k)^2)≤K*h⁻¹^2 at hb
      nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg u),mul_le_mul_of_nonneg_right hb (sq_nonneg v)]

#print axioms actual_physical_lattice_finite_root_mass
#print axioms actual_physical_lattice_root_gradient_budget
end LiebFiniteSpinSewing
