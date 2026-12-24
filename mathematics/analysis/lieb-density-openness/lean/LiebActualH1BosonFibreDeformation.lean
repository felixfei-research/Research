import LiebActualH1BosonTheorem

/-! The normalized segment in the density space lifts via the same
canonical parametric section. The generic retraction identities and
continuity are applied to the actual H¹₀ subtypes below. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
local notation "I" => Set.Icc (0:ℝ) 1

variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "S" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

theorem actual_boson_fibre_strong_deformation_retract (hD : 2<(m+1)*(d+1)) {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (b:R Ω) :
    ∃ H:S Ω×I→S Ω,Continuous H ∧ (∀ p,H (p,⟨0,by norm_num⟩)=p) ∧
      (∀ p,actualBosonicDensityMap hΩ (H (p,⟨1,by norm_num⟩))=b) ∧
      (∀ p:S Ω,actualBosonicDensityMap hΩ p=b→∀ t,H (p,t)=p) :=
  actual_section_deformation_retract (X:=S Ω) (Y:=R Ω) (actualBosonicDensityMap hΩ)
    (fun q=>actualBosonLift hΩ u hu q.1 q.2) (fun q=>actualDensitySegment q.1.1 q.1.2 q.2)
    (actual_bosonic_density_map_continuous hΩ) (actual_boson_lift_continuous hD hΩ u hu)
    (actual_density_segment_continuous (m:=m) (d:=d) (Ω:=Ω))
    (actual_bosonic_density_lift_right_inverse hΩ u hu) (actual_bosonic_density_lift_diagonal hΩ u hu)
    actual_density_segment_left actual_density_segment_right actual_density_segment_constant b

theorem actual_boson_fibre_contracts_from_sphere_contraction (hD : 2<(m+1)*(d+1)) {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (b:R Ω)
    (p0:S Ω) (C:S Ω×I→S Ω) (hC:Continuous C)
    (h0:∀ p,C (p,⟨0,by norm_num⟩)=p) (h1:∀ p,C (p,⟨1,by norm_num⟩)=p0) :
    ∃ p1:{p:S Ω // actualBosonicDensityMap hΩ p=b},∃ H:{p:S Ω // actualBosonicDensityMap hΩ p=b}×I→{p:S Ω // actualBosonicDensityMap hΩ p=b},
      Continuous H ∧ (∀ p,H (p,⟨0,by norm_num⟩)=p) ∧ ∀ p,H (p,⟨1,by norm_num⟩)=p1 :=
  actual_section_fibre_contracts (X:=S Ω) (Y:=R Ω) (actualBosonicDensityMap hΩ)
    (fun q=>actualBosonLift hΩ u hu q.1 q.2) (actual_boson_lift_continuous hD hΩ u hu)
    (actual_bosonic_density_lift_right_inverse hΩ u hu) (actual_bosonic_density_lift_diagonal hΩ u hu) b p0 C hC h0 h1

#print axioms actual_boson_fibre_strong_deformation_retract
#print axioms actual_boson_fibre_contracts_from_sphere_contraction
end LiebFiniteSpinSewing
