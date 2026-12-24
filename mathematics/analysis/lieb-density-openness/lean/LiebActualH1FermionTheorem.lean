import LiebActualH1LiftIdentities

/-! Theorem 1, fermionic case, on the actual zero-extension
H¹₀ completion spaces. The two equations give openness and
the homotopy lifting property for every parameter space. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

theorem actual_parametric_section_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p:X→Y) (T:X×Y→X) (hT:Continuous T) (hR:∀ x y,p (T (x,y))=y) (hD:∀ x,T (x,p x)=x) :
    IsOpenMap p := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x,hx,rfl⟩
  let g:Y→X:=fun z=>T (x,z)
  have hg:Continuous g:=hT.comp (continuous_const.prodMk continuous_id)
  have hG:IsOpen (g ⁻¹' U):=hU.preimage hg
  have hGy : p x∈g ⁻¹' U := by
    change T (x,p x)∈U
    rwa [hD]
  apply Filter.mem_of_superset (hG.mem_nhds hGy)
  intro z hz
  exact ⟨g z,hz,hR x z⟩

theorem actual_parametric_section_homotopy_lift {X Y A I : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace I]
    (p:X→Y) (T:X×Y→X) (hT:Continuous T) (hR:∀ x y,p (T (x,y))=y) (hD:∀ x,T (x,p x)=x)
    (i0:I) (g:A→X) (h:A×I→Y) (hg:Continuous g) (hh:Continuous h) (h0:∀ a,h (a,i0)=p (g a)) :
    ∃ H:A×I→X,Continuous H ∧ (∀ a,H (a,i0)=g a) ∧ ∀ a i,p (H (a,i))=h (a,i) := by
  refine ⟨fun ai=>T (g ai.1,h ai),hT.comp ((hg.comp continuous_fst).prodMk hh),?_,?_⟩
  · intro a
    change T (g a,h (a,i0))=g a
    rw [h0,hD]
  · intro a i
    exact hR _ _

variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d

theorem actual_H1_fermionic_density_lifting_theorem {Ω : Set E} (hΩ:IsOpen Ω)
    (u:K) (hu:‖u‖=1) :
    Continuous (actualDensityMap (m:=m) (s:=s) (K:=K) hΩ) ∧
    ∃ T:S Ω×R Ω→S Ω, Continuous T ∧
      (∀ p t,actualDensityMap hΩ (T (p,t))=t) ∧
      (∀ p,T (p,actualDensityMap hΩ p)=p) ∧
      IsOpenMap (actualDensityMap (m:=m) (s:=s) (K:=K) hΩ) := by
  refine ⟨actual_density_map_continuous hΩ,fun q=>actualFermionLift hΩ u hu q.1 q.2,
    actual_fermion_lift_continuous hΩ u hu,actual_density_lift_right_inverse hΩ u hu,
    actual_density_lift_diagonal hΩ u hu,?_⟩
  exact actual_parametric_section_isOpenMap _ _ (actual_fermion_lift_continuous hΩ u hu)
    (actual_density_lift_right_inverse hΩ u hu) (actual_density_lift_diagonal hΩ u hu)

theorem actual_H1_fermionic_density_hurewicz {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1)
    {A : Type*} [TopologicalSpace A] (g:A→S Ω)
    (h:A×Set.Icc (0:ℝ) 1→R Ω) (hg:Continuous g) (hh:Continuous h)
    (h0:∀ a,h (a,⟨0,by norm_num⟩)=actualDensityMap hΩ (g a)) :
    ∃ H:A×Set.Icc (0:ℝ) 1→S Ω,Continuous H ∧ (∀ a,H (a,⟨0,by norm_num⟩)=g a) ∧
      ∀ a i,actualDensityMap hΩ (H (a,i))=h (a,i) :=
  actual_parametric_section_homotopy_lift _ _ (actual_fermion_lift_continuous hΩ u hu)
    (actual_density_lift_right_inverse hΩ u hu) (actual_density_lift_diagonal hΩ u hu) _ g h hg hh h0

#print axioms actual_parametric_section_isOpenMap
#print axioms actual_parametric_section_homotopy_lift
#print axioms actual_H1_fermionic_density_lifting_theorem
#print axioms actual_H1_fermionic_density_hurewicz
end LiebFiniteSpinSewing
