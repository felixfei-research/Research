import CDBipMomentBody
import Mathlib.LinearAlgebra.Dual.Lemmas

open Set LinearMap Submodule
noncomputable section
namespace CDBipartite

theorem feature_span : Submodule.span ℝ (featXYZ '' omega) = ⊤ := by
  by_contra h
  let K := Submodule.span ℝ (featXYZ '' omega)
  obtain ⟨f,hf,hzero⟩ := K.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h) inferInstance
  let F := f.toContinuousLinearMap
  let c := fun i => F (Pi.single i 1)
  have hc : c≠0 := by
    intro hc
    apply hf
    apply LinearMap.ext
    intro v
    have := dual_is_pairing F v
    change F v = 0
    change F v=pair25 c v at this
    rw [hc] at this
    simpa [pair25] using this
  obtain ⟨x,y,z,hS,hz⟩ := feat_total c hc
  have hmem : feat x y z∈K := subset_span ⟨(x,y,z),hS,rfl⟩
  have hI : f (feat x y z)∈K.map f := mem_map_of_mem (f := f) hmem
  rw [hzero,Submodule.mem_bot] at hI
  exact hz (by rw [←dual_is_pairing F,show F (feat x y z)=f (feat x y z) by rfl,hI])

theorem feat_ext {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : V25→ₗ[ℝ] E) (h : ∀ p∈omega, f (featXYZ p)=g (featXYZ p)) : f=g := by
  have hp : featXYZ '' omega ⊆ LinearMap.ker (f-g) := by
    rintro - ⟨p,hp,rfl⟩
    change featXYZ p ∈ LinearMap.ker (f-g)
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact h p hp
  have ht := Submodule.span_le.mpr hp
  rw [feature_span,top_le_iff] at ht
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp ht)

#print axioms feat_ext
end CDBipartite
