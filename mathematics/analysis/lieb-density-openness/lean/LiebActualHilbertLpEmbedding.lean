import LiebActualH1HilbertSubspace

/-! Extend an ℓ² sequence by zero along an injective map on its
index set. This is a genuine linear isometry, not an assumed
infinite-dimensional contraction. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {ι : Type*}
local notation "L" => lp (fun _ : ι=>ℝ) 2

def actualLpExtendValue (f:ι→ι) (v:L) (j:ι) : ℝ := Function.extend f (fun i=>v i) (fun _=>0) j

theorem actual_lp_extend_image (f:ι→ι) (hf:Function.Injective f) (v:L) (i:ι) :
    actualLpExtendValue f v (f i)=v i := congrFun (Function.extend_comp hf (fun j=>v j) (fun _=>0)) i

theorem actual_lp_extend_outside (f:ι→ι) (v:L) (i:ι) (hi:i∉Set.range f) :
    actualLpExtendValue f v i=0 := Function.extend_apply' _ _ _ hi

theorem actual_lp_extend_mem (f:ι→ι) (hf:Function.Injective f) (v:L) :
    Memℓp (actualLpExtendValue f v) 2 := by
  apply memℓp_gen
  have h:=lp.memℓp v
  unfold Memℓp at h
  simp only [show (2:ENNReal)≠0 by norm_num,show (2:ENNReal)≠⊤ by simp,if_false] at h
  let g (i:ι):ℝ:=‖actualLpExtendValue f v i‖^(2:ENNReal).toReal
  have h0 : ∀ i∉Set.range f,g i=0 := by
    intro i hi
    simp [g,actual_lp_extend_outside f v i hi]
  have hs:Summable (g ∘ f) := h.congr (fun i=>by simp [g,actual_lp_extend_image f hf v i])
  obtain ⟨a,ha⟩:=hs
  exact ⟨a,(hf.hasSum_iff h0).mp ha⟩

def actualLpExtend (f:ι→ι) (hf:Function.Injective f) (v:L) : L :=
  ⟨actualLpExtendValue f v,actual_lp_extend_mem f hf v⟩

theorem actual_lp_extend_norm (f:ι→ι) (hf:Function.Injective f) (v:L) :
    ‖actualLpExtend f hf v‖=‖v‖ := by
  have hS : ‖actualLpExtend f hf v‖^(2:ENNReal).toReal=‖v‖^(2:ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ENNReal).toReal),lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ENNReal).toReal)]
    have hSupport : Function.support (fun i=>‖actualLpExtend f hf v i‖^(2:ENNReal).toReal) ⊆ Set.range f := by
      intro i hi
      by_contra h
      exact hi (by change ‖actualLpExtendValue f v i‖^(2:ENNReal).toReal=0; simp [actual_lp_extend_outside f v i h])
    rw [←hf.tsum_eq hSupport]
    apply tsum_congr
    intro i
    change ‖actualLpExtendValue f v (f i)‖^(2:ENNReal).toReal=_
    rw [actual_lp_extend_image f hf]
  norm_num [Real.rpow_two] at hS
  nlinarith only [norm_nonneg (actualLpExtend f hf v),norm_nonneg v,hS]

def actualLpExtendIsometry (f:ι→ι) (hf:Function.Injective f) : L→ₗᵢ[ℝ] L where
  toFun:=actualLpExtend f hf
  map_add' v w:=by
    apply lp.ext
    funext i
    by_cases hi:i∈Set.range f
    · obtain ⟨j,rfl⟩:=hi
      change actualLpExtendValue f (v+w) (f j)=actualLpExtendValue f v (f j)+actualLpExtendValue f w (f j)
      simp only [actual_lp_extend_image f hf,lp.coeFn_add,Pi.add_apply]
    · change actualLpExtendValue f (v+w) i=actualLpExtendValue f v i+actualLpExtendValue f w i
      simp only [actual_lp_extend_outside _ _ _ hi,add_zero]
  map_smul' c v:=by
    apply lp.ext
    funext i
    by_cases hi:i∈Set.range f
    · obtain ⟨j,rfl⟩:=hi
      change actualLpExtendValue f (c • v) (f j)=c • actualLpExtendValue f v (f j)
      simp only [actual_lp_extend_image f hf,lp.coeFn_smul,Pi.smul_apply]
    · change actualLpExtendValue f (c • v) i=c • actualLpExtendValue f v i
      simp only [actual_lp_extend_outside _ _ _ hi,smul_zero]
  norm_map':=actual_lp_extend_norm f hf

#print axioms actual_lp_extend_image
#print axioms actual_lp_extend_outside
#print axioms actual_lp_extend_mem
#print axioms actual_lp_extend_norm
#print axioms actualLpExtendIsometry
end LiebFiniteSpinSewing
