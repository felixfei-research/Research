import LiebActualPhysicalLatticeEnergyBudget

/-! Each actual localized root produces a genuine normalized
Harriman component, with the zero-mass cells contributing exactly
zero almost everywhere. Both mass and full Cartesian kinetic bounds
are derived, and spatial support is preserved pointwise. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "Z" => (Fin d→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_optional_physical_root_Harriman (F : ActualPhysicalRootApprox d) :
    ∃ H : Option (ActualHarrimanPhysicalInput d),
      (∀ A,H=some A→A.f=F.f ∧ A.df=F.df ∧
        (∀ᵐ t ∂volume,(∫ y : Z,(A.f ((0:Fin (d+1)).insertNth t y))^2)=(A.a t)^2)) ∧
      (∀ᵐ x ∂volume,actualOptionalHarrimanRoot H x=F.f x) ∧
      (∫ x,((actualHarrimanPhysicalConfigOption N H).value x)^2)=(∫ x,(F.f x)^2)/((N+1:ℕ):ℝ) ∧
      (∑ i : I,∫ x,((actualHarrimanPhysicalConfigOption N H).jet i x)^2)≤
        actualHarrimanKineticConstant N*(∑ j,∫ x,(F.df j x)^2) := by
  by_cases hm : 0<∫ x,(F.f x)^2
  · obtain ⟨H,hf,hdf,hM,hMarg,hE⟩ := actual_positive_root_to_Harriman_input F hm
    have hA : (∫ t,(H.da t)^2)≤∑ j,∫ x,(H.df j x)^2 := by
      apply hE.trans
      rw [hdf]
      exact Finset.single_le_sum (f:=fun j : Fin (d+1)=>∫ x,(F.df j x)^2) (fun j _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ 0)
    refine ⟨some H,?_,?_,?_,?_⟩
    · intro A h
      have he : H=A := Option.some.inj h
      subst A
      exact ⟨hf,hdf,hMarg⟩
    · filter_upwards [] with x
      change H.f x=F.f x
      rw [hf]
    · change (∫ x,((H.config N).value x)^2)=_
      rw [actual_harriman_physical_component_mass H hMarg,hM]
    · change (∑ i : I,∫ x,((H.config N).jet i x)^2)≤_
      rw [←hdf]
      exact actual_harriman_physical_full_kinetic H hMarg hA
  · have hz : (∫ x,(F.f x)^2)=0 := le_antisymm (le_of_not_gt hm) (integral_nonneg fun _=>sq_nonneg _)
    have hI := (memLp_two_iff_integrable_sq F.fMem.aestronglyMeasurable).mp F.fMem
    have hAe := (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg (F.f x)) hI).mp hz
    refine ⟨none,by simp,?_,?_,?_⟩
    · filter_upwards [hAe] with x hx
      change (F.f x)^2=0 at hx
      change 0=F.f x
      nlinarith
    · simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,hz]
    · simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig]
      exact mul_nonneg (actual_Harriman_kinetic_constant_nonnegative N)
        (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _)

theorem actual_lattice_Harriman_components (F : ActualPhysicalRootApprox d) (h : ℝ) (hh : 0<h) :
    ∃ H : ℕ→Option (ActualHarrimanPhysicalInput d),
      (∀ k A,H k=some A→A.f=(fun x=>actualPhysicalLatticeEta h k x*F.f x) ∧
        (∀ᵐ t ∂volume,(∫ y : Z,(A.f ((0:Fin (d+1)).insertNth t y))^2)=(A.a t)^2)) ∧
      (∀ k,∀ᵐ x ∂volume,actualOptionalHarrimanRoot (H k) x=actualPhysicalLatticeEta h k x*F.f x) ∧
      (∀ k,(∫ x,((actualHarrimanPhysicalConfigOption N (H k)).value x)^2)=
        (∫ x,((actualPhysicalLatticeRoot F h hh k).f x)^2)/((N+1:ℕ):ℝ)) ∧
      ∀ k,(∑ i : I,∫ x,((actualHarrimanPhysicalConfigOption N (H k)).jet i x)^2)≤
        actualHarrimanKineticConstant N*(∑ j,∫ x,((actualPhysicalLatticeRoot F h hh k).df j x)^2) := by
  let R := fun k=>actualPhysicalLatticeRoot F h hh k
  have hEach (k : ℕ) := actual_optional_physical_root_Harriman (N:=N) (R k)
  choose H hH hAe hM hE using hEach
  refine ⟨H,?_,?_,hM,hE⟩
  · intro k A h
    have he := hH k A h
    exact ⟨he.1.trans (actual_physical_lattice_root_value_jet F _ hh k).1,he.2.2⟩
  · intro k
    filter_upwards [hAe k] with x hx
    rw [hx,(actual_physical_lattice_root_value_jet F h hh k).1]

#print axioms actual_optional_physical_root_Harriman
#print axioms actual_lattice_Harriman_components
end LiebFiniteSpinSewing
