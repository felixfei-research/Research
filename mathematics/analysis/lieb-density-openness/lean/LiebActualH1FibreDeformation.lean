import LiebActualH1DensitySegment

/-! The normalized segment in the density space lifts via the same
canonical parametric section. The generic retraction identities and
continuity are applied to the actual H¹₀ subtypes below. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
local notation "I" => Set.Icc (0:ℝ) 1

theorem actual_section_deformation_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p:X→Y) (T:X×Y→X) (seg:(Y×Y)×I→Y)
    (hp:Continuous p) (hT:Continuous T) (hseg:Continuous seg)
    (hR:∀ x y,p (T (x,y))=y) (hD:∀ x,T (x,p x)=x)
    (hL:∀ a b,seg ((a,b),⟨0,by norm_num⟩)=a)
    (hF:∀ a b,seg ((a,b),⟨1,by norm_num⟩)=b)
    (hC:∀ a t,seg ((a,a),t)=a) (b:Y) :
    ∃ H:X×I→X,Continuous H ∧ (∀ x,H (x,⟨0,by norm_num⟩)=x) ∧
      (∀ x,p (H (x,⟨1,by norm_num⟩))=b) ∧
      (∀ x:X,p x=b→∀ t,H (x,t)=x) := by
  let v (q:X×I): (Y×Y)×I:=((p q.1,b),q.2)
  have hv:Continuous v:=((hp.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
  refine ⟨fun q=>T (q.1,seg (v q)),hT.comp (continuous_fst.prodMk (hseg.comp hv)),?_,?_,?_⟩
  · intro x
    change T (x,seg ((p x,b),⟨0,by norm_num⟩))=x
    rw [hL,hD]
  · intro x
    change p (T (x,seg ((p x,b),⟨1,by norm_num⟩)))=b
    rw [hF,hR]
  · intro x hx t
    change T (x,seg ((p x,b),t))=x
    rw [←hx,hC,hD]

theorem actual_section_fibre_contracts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p:X→Y) (T:X×Y→X) (hT:Continuous T) (hR:∀ x y,p (T (x,y))=y) (hD:∀ x,T (x,p x)=x)
    (b:Y) (x0:X) (C:X×I→X) (hC:Continuous C)
    (h0:∀ x,C (x,⟨0,by norm_num⟩)=x) (h1:∀ x,C (x,⟨1,by norm_num⟩)=x0) :
    ∃ x1:{x:X // p x=b},∃ H:{x:X // p x=b}×I→{x:X // p x=b},Continuous H ∧
      (∀ x,H (x,⟨0,by norm_num⟩)=x) ∧ ∀ x,H (x,⟨1,by norm_num⟩)=x1 := by
  let r (x:X):{x:X // p x=b}:=⟨T (x,b),hR x b⟩
  have hr:Continuous r := (hT.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  refine ⟨r x0,fun q=>r (C (q.1.1,q.2)),hr.comp
    (hC.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)),?_,?_⟩
  · intro x
    change r (C (x.1,⟨0,by norm_num⟩))=x
    rw [h0]
    apply Subtype.ext
    change T (x.1,b)=x.1
    exact (congrArg (fun y=>T (x.1,y)) x.2).symm.trans (hD _)
  · intro x
    change r (C (x.1,⟨1,by norm_num⟩))=r x0
    rw [h1]

variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d

theorem actual_fibre_strong_deformation_retract {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (b:R Ω) :
    ∃ H:S Ω×I→S Ω,Continuous H ∧ (∀ p,H (p,⟨0,by norm_num⟩)=p) ∧
      (∀ p,actualDensityMap hΩ (H (p,⟨1,by norm_num⟩))=b) ∧
      (∀ p:S Ω,actualDensityMap hΩ p=b→∀ t,H (p,t)=p) :=
  actual_section_deformation_retract (X:=S Ω) (Y:=R Ω) (actualDensityMap hΩ)
    (fun q=>actualFermionLift hΩ u hu q.1 q.2) (fun q=>actualDensitySegment q.1.1 q.1.2 q.2)
    (actual_density_map_continuous hΩ) (actual_fermion_lift_continuous hΩ u hu)
    (actual_density_segment_continuous (m:=m) (d:=d) (Ω:=Ω))
    (actual_density_lift_right_inverse hΩ u hu) (actual_density_lift_diagonal hΩ u hu)
    actual_density_segment_left actual_density_segment_right actual_density_segment_constant b

theorem actual_fibre_contracts_from_sphere_contraction {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (b:R Ω)
    (p0:S Ω) (C:S Ω×I→S Ω) (hC:Continuous C)
    (h0:∀ p,C (p,⟨0,by norm_num⟩)=p) (h1:∀ p,C (p,⟨1,by norm_num⟩)=p0) :
    ∃ p1:{p:S Ω // actualDensityMap hΩ p=b},∃ H:{p:S Ω // actualDensityMap hΩ p=b}×I→{p:S Ω // actualDensityMap hΩ p=b},
      Continuous H ∧ (∀ p,H (p,⟨0,by norm_num⟩)=p) ∧ ∀ p,H (p,⟨1,by norm_num⟩)=p1 :=
  actual_section_fibre_contracts (X:=S Ω) (Y:=R Ω) (actualDensityMap hΩ)
    (fun q=>actualFermionLift hΩ u hu q.1 q.2) (actual_fermion_lift_continuous hΩ u hu)
    (actual_density_lift_right_inverse hΩ u hu) (actual_density_lift_diagonal hΩ u hu) b p0 C hC h0 h1

#print axioms actual_section_deformation_retract
#print axioms actual_section_fibre_contracts
#print axioms actual_fibre_strong_deformation_retract
#print axioms actual_fibre_contracts_from_sphere_contraction
end LiebFiniteSpinSewing
