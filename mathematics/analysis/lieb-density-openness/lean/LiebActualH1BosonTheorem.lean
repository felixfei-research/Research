import LiebActualH1BosonLiftIdentities

/-! Theorem 1, bosonic case, on the actual zero-extension
H¹₀ completion spaces. The two equations give openness and
the homotopy lifting property for every parameter space. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "S" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

theorem actual_H1_bosonic_density_lifting_theorem (hD : 2<(m+1)*(d+1)) {Ω : Set E} (hΩ:IsOpen Ω)
    (u:K) (hu:‖u‖=1) :
    Continuous (actualBosonicDensityMap (m:=m) (s:=s) (K:=K) hΩ) ∧
    ∃ T:S Ω×R Ω→S Ω, Continuous T ∧
      (∀ p t,actualBosonicDensityMap hΩ (T (p,t))=t) ∧
      (∀ p,T (p,actualBosonicDensityMap hΩ p)=p) ∧
      IsOpenMap (actualBosonicDensityMap (m:=m) (s:=s) (K:=K) hΩ) := by
  refine ⟨actual_bosonic_density_map_continuous hΩ,fun q=>actualBosonLift hΩ u hu q.1 q.2,
    actual_boson_lift_continuous hD hΩ u hu,actual_bosonic_density_lift_right_inverse hΩ u hu,
    actual_bosonic_density_lift_diagonal hΩ u hu,?_⟩
  exact actual_parametric_section_isOpenMap _ _ (actual_boson_lift_continuous hD hΩ u hu)
    (actual_bosonic_density_lift_right_inverse hΩ u hu) (actual_bosonic_density_lift_diagonal hΩ u hu)

theorem actual_H1_bosonic_density_hurewicz (hD : 2<(m+1)*(d+1)) {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1)
    {A : Type*} [TopologicalSpace A] (g:A→S Ω)
    (h:A×Set.Icc (0:ℝ) 1→R Ω) (hg:Continuous g) (hh:Continuous h)
    (h0:∀ a,h (a,⟨0,by norm_num⟩)=actualBosonicDensityMap hΩ (g a)) :
    ∃ H:A×Set.Icc (0:ℝ) 1→S Ω,Continuous H ∧ (∀ a,H (a,⟨0,by norm_num⟩)=g a) ∧
      ∀ a i,actualBosonicDensityMap hΩ (H (a,i))=h (a,i) :=
  actual_parametric_section_homotopy_lift _ _ (actual_boson_lift_continuous hD hΩ u hu)
    (actual_bosonic_density_lift_right_inverse hΩ u hu) (actual_bosonic_density_lift_diagonal hΩ u hu) _ g h hg hh h0

#print axioms actual_H1_bosonic_density_lifting_theorem
#print axioms actual_H1_bosonic_density_hurewicz
end LiebFiniteSpinSewing
