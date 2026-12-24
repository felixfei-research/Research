import LiebActualH1FibreContractibility

/-! The nonempty-domain physical seed constructed in R37 yields
an unconditional continuous section of the actual fermionic
density-root map, hence surjectivity as well as its parametric
right inverse. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
theorem actual_parametric_section_global {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p:X→Y) (T:X×Y→X) (hT:Continuous T) (hR:∀ x y,p (T (x,y))=y) (x0:X) :
    ∃ g:Y→X,Continuous g ∧ Function.RightInverse g p :=
  ⟨fun y=>T (x0,y),hT.comp (continuous_const.prodMk continuous_id),hR x0⟩

variable {m d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d

theorem actual_H1_fermion_continuous_section {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1) :
    ∃ g:R Ω→S Ω,Continuous g ∧ Function.RightInverse g (actualDensityMap hΩ) := by
  obtain ⟨P,hP⟩:=actual_fermion_disjoint_support_orthonormal (m:=m) (s:=s) hΩ hne u hu
  exact actual_parametric_section_global (X:=S Ω) (Y:=R Ω) (actualDensityMap hΩ)
    (fun q=>actualFermionLift hΩ u hu q.1 q.2) (actual_fermion_lift_continuous hΩ u hu)
    (actual_density_lift_right_inverse hΩ u hu) (P 0)

theorem actual_H1_fermion_density_surjective {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1) :
    Function.Surjective (actualDensityMap (m:=m) (s:=s) (K:=K) hΩ) := by
  obtain ⟨g,hg,hR⟩:=actual_H1_fermion_continuous_section (m:=m) (s:=s) hΩ hne u hu
  exact hR.surjective

#print axioms actual_parametric_section_global
#print axioms actual_H1_fermion_continuous_section
#print axioms actual_H1_fermion_density_surjective
end LiebFiniteSpinSewing
