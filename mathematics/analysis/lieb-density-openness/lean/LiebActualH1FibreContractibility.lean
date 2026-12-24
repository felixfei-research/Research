import Mathlib.Analysis.InnerProductSpace.ProdL2
import LiebActualHilbertPuncturedContraction
import LiebActualH1FibreDeformation

/-! Actual Corollary 2 for the entire fermionic branch.
The physical Sobolev state sphere is explicitly contracted through
the true Hilbert basis shift and radial L² normalization, established
nonempty/infinite dimensional from disjoint supported physical
states. Composing with the actual density-preserving retraction
contracts each fibre, without a contractibility premise. -/
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2048
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "M" => actualFermionHilbertSubspace (m:=m) (s:=s) (K:=K)
local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d
local notation "I" => Set.Icc (0:ℝ) 1

theorem actual_fermion_state_sphere_contraction {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1) :
    ∃ p0:S Ω,∃ C:S Ω×I→S Ω,Continuous C ∧
      (∀ p,C (p,⟨0,by norm_num⟩)=p) ∧ ∀ p,C (p,⟨1,by norm_num⟩)=p0 := by
  let P := {z:M Ω // z≠0}
  let i (p:S Ω):P := ⟨actualFermionUnnormalizedHilbert p,actual_fermion_unnormalized_Hilbert_nonzero p⟩
  let r (z:P):S Ω:=actualFermionNormalizedClass z.1 z.2
  have hi:Continuous i := actual_fermion_unnormalized_Hilbert_continuous.subtype_mk _
  have hr:Continuous r := actual_fermion_normalized_class_continuous (fun z:P=>z.1) continuous_subtype_val (fun z=>z.2)
  have hRec:∀ p:S Ω,r (i p)=p := actual_fermion_normalized_class_recovers
  exact actual_retract_punctured_Hilbert_contraction (H:=M Ω) (X:=S Ω)
    (actual_fermion_Hilbert_infinite_dimension (m:=m) (s:=s) hΩ hne u hu) i r hi hr hRec

theorem actual_H1_fermionic_density_fibres_contractible {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1)
    (b:R Ω) :
    ∃ p0:{p:S Ω // actualDensityMap hΩ p=b},∃ C:{p:S Ω // actualDensityMap hΩ p=b}×I→{p:S Ω // actualDensityMap hΩ p=b},
      Continuous C ∧ (∀ p,C (p,⟨0,by norm_num⟩)=p) ∧ ∀ p,C (p,⟨1,by norm_num⟩)=p0 := by
  obtain ⟨p0,C,hC,h0,h1⟩ := actual_fermion_state_sphere_contraction (m:=m) (s:=s) hΩ hne u hu
  exact actual_fibre_contracts_from_sphere_contraction hΩ u hu b p0 C hC h0 h1

#print axioms actual_fermion_state_sphere_contraction
#print axioms actual_H1_fermionic_density_fibres_contractible
end LiebFiniteSpinSewing
