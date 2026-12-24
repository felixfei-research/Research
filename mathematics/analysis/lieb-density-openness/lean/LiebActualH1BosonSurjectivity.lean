import LiebActualH1BosonFibreContractibility

/-! The nonempty-domain physical seed constructed in R37 yields
an unconditional continuous section of the actual bosonic
density-root map, hence surjectivity as well as its parametric
right inverse. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "S" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

theorem actual_H1_boson_continuous_section (hD : 2<(m+1)*(d+1)) {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1) :
    ∃ g:R Ω→S Ω,Continuous g ∧ Function.RightInverse g (actualBosonicDensityMap hΩ) := by
  obtain ⟨P,hP⟩:=actual_boson_disjoint_support_orthonormal (m:=m) (s:=s) hΩ hne u hu
  exact actual_parametric_section_global (X:=S Ω) (Y:=R Ω) (actualBosonicDensityMap hΩ)
    (fun q=>actualBosonLift hΩ u hu q.1 q.2) (actual_boson_lift_continuous hD hΩ u hu)
    (actual_bosonic_density_lift_right_inverse hΩ u hu) (P 0)

theorem actual_H1_boson_density_surjective (hD : 2<(m+1)*(d+1)) {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1) :
    Function.Surjective (actualBosonicDensityMap (m:=m) (s:=s) (K:=K) hΩ) := by
  obtain ⟨g,hg,hR⟩:=actual_H1_boson_continuous_section (m:=m) (s:=s) hD hΩ hne u hu
  exact hR.surjective

#print axioms actual_H1_boson_continuous_section
#print axioms actual_H1_boson_density_surjective
end LiebFiniteSpinSewing
