import RobinDirichletGlobalWeak
import RobinGlobalDilationStrong
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 900000
def robinDilationHomeo (c : Point dim) (s : ℝ) (hs : s≠0) : Point dim ≃ₜ Point dim :=
  (Homeomorph.addLeft (-c)).trans ((Homeomorph.smul (Units.mk0 s hs)).trans (Homeomorph.addLeft c))
theorem robin_dilation_homeo_apply (c : Point dim) (s : ℝ) (hs : s≠0) (x : Point dim) :
    robinDilationHomeo c s hs x=dilation c s x := by
  change c+s•(-c+x)=_
  unfold dilation
  abel_nf
theorem robin_dilation_inverse (c : Point dim) {s : ℝ} (hs : s≠0) (x : Point dim) :
    dilation c s⁻¹ (dilation c s x)=x := by
  unfold dilation
  rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs,one_smul,add_sub_cancel]
theorem dirichlet_contraction_margin (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ∃ ε : ℝ,0<ε ∧ cthickening ε (closure K.carrier)⊆dilation c s⁻¹ '' K.carrier := by
  let T:=robinDilationHomeo c s⁻¹ (inv_ne_zero hs.ne')
  have hT : ∀ x,T x=dilation c s⁻¹ x:=robin_dilation_homeo_apply _ _ _
  have hO : IsOpen (dilation c s⁻¹ '' K.carrier) := by
    have H : IsOpen (T '' K.carrier):=T.isOpenMap _ K.open_carrier
    simpa only [show (T:Point dim→Point dim)=dilation c s⁻¹ from funext hT] using H
  have hsub : closure K.carrier⊆dilation c s⁻¹ '' K.carrier := by
    intro z hz
    exact ⟨dilation c s z,dilation_inward K hc hs.le hs1 ⟨z,hz,rfl⟩,robin_dilation_inverse c hs.ne' z⟩
  exact K.compactClosure.exists_cthickening_subset_open hO hsub
theorem dirichlet_contracted_mollifier_support (K : Region dim) {c : Point dim} {s ε : ℝ}
    (hs : 0<s) (hε : 0<ε) (hMargin : cthickening ε (closure K.carrier)⊆dilation c s⁻¹ '' K.carrier)
    (u : BulkL2 K.carrier) :
    HasCompactSupport (robinMollFun K ε hε u∘dilation c s⁻¹) ∧
    tsupport (robinMollFun K ε hε u∘dilation c s⁻¹)⊆K.carrier := by
  let T:=robinDilationHomeo c s⁻¹ (inv_ne_zero hs.ne')
  have heq : (T:Point dim→Point dim)=dilation c s⁻¹:=funext (robin_dilation_homeo_apply _ _ _)
  have H : HasCompactSupport (robinMollFun K ε hε u) := by
    unfold HasCompactSupport
    exact (K.compactClosure.cthickening (r:=ε)).of_isClosed_subset (isClosed_tsupport _) (robin_mollFun_support_near K hε u)
  refine ⟨?_,?_⟩
  · rw [←heq]
    exact H.comp_homeomorph T
  · rw [←heq,show tsupport (robinMollFun K ε hε u∘T)=T ⁻¹' tsupport (robinMollFun K ε hε u) by
      change closure (T ⁻¹' Function.support (robinMollFun K ε hε u))=T ⁻¹' closure (Function.support (robinMollFun K ε hε u))
      rw [T.preimage_closure]]
    intro z hz
    have H:=hMargin (robin_mollFun_support_near K hε u hz)
    obtain ⟨v,hv,he⟩:=H
    have hEq : T v=T z:=(congrFun heq v).trans he
    exact T.injective hEq ▸ hv
#print axioms robin_dilation_inverse
#print axioms dirichlet_contraction_margin
#print axioms dirichlet_contracted_mollifier_support
end RobinFull
