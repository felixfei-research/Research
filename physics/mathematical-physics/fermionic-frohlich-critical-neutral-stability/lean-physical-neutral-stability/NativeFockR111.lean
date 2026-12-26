import NativeFockR110

/-! Literal finite spin and preserved fermionic exchange after freezing
anchor positions and the remaining external variables. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

abbrev FiniteSpinTensor (ι:Type*)[Fintype ι](q:ℕ):=EuclideanSpace ℝ (ι→Fin q)

def SimultaneousFermionic {n q:ℕ}(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q):Prop :=
  ∀ (X:ι→PhysSpace)(t:Sector n)(s:ι→Fin q)(i j:ι),i≠j→
    F (X∘Equiv.swap i j,t) (s∘Equiv.swap i j)= -F (X,t) s

def FixedSpeciesFermionic {κ:Type*}[DecidableEq κ][Fintype κ] {q:ℕ}
    (s:κ→Fin q)(f:(κ→PhysSpace)→ℝ):Prop :=
  ∀ (X:κ→PhysSpace)(i j:κ),i≠j→s i=s j→f (X∘Equiv.swap i j)= -f X

theorem same_spin_swap_invariant {q:ℕ}(s:ι→Fin q)(i j:ι)(h:s i=s j):
    s∘Equiv.swap i j=s := by
  funext k
  change s (Equiv.swap i j k)=s k
  by_cases hi:k=i
  · subst k
    rw [Equiv.swap_apply_left]
    exact h.symm
  · by_cases hj:k=j
    · subst k
      rw [Equiv.swap_apply_right]
      exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem simultaneous_fermionic_fixed_species {n q:ℕ}
    (F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)(hF:SimultaneousFermionic F)
    (t:Sector n)(s:ι→Fin q):
    FixedSpeciesFermionic s (fun X=>F (X,t) s) := by
  intro X i j hij hs
  have H:=hF X t s i j hij
  rw [same_spin_swap_invariant s i j hs] at H
  exact H

theorem joinMask_swap_free (σ:Mask ι)(z:AnchorIndex σ→PhysSpace)(Y:ProbeIndex σ→PhysSpace)
    (i j:ProbeIndex σ):
    joinMask σ (z,Y∘Equiv.swap i j)= (joinMask σ (z,Y))∘Equiv.swap i.1 j.1 := by
  classical
  funext k
  by_cases hi:k=i.1
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_left,joinMask_probe σ _ i,joinMask_probe σ _ j]
    simp
  · by_cases hj:k=j.1
    · subst k
      rw [Function.comp_apply,Equiv.swap_apply_right,joinMask_probe σ _ j,joinMask_probe σ _ i]
      simp
    · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
      by_cases H:k∈anchorSet σ
      · rw [joinMask_anchor σ _ ⟨k,H⟩,joinMask_anchor σ _ ⟨k,H⟩]
      · let k':ProbeIndex σ:=⟨k,H⟩
        have hi':k'≠i:=fun h=>hi (congrArg Subtype.val h)
        have hj':k'≠j:=fun h=>hj (congrArg Subtype.val h)
        change joinMask σ (z,Y∘Equiv.swap i j) k'.1=joinMask σ (z,Y) k'.1
        rw [joinMask_probe σ _ k',joinMask_probe σ _ k']
        simp [Equiv.swap_apply_of_ne_of_ne hi' hj']

def frozenSpeciesState {n q:ℕ}(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (σ:Mask ι)(z:AnchorIndex σ→PhysSpace)(s:ι→Fin q)(t:Sector n)(Y:ProbeIndex σ→PhysSpace):ℝ :=
  F (joinMask σ (z,Y),t) s

theorem frozen_species_fermionic {n q:ℕ}(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hF:SimultaneousFermionic F)(σ:Mask ι)(z:AnchorIndex σ→PhysSpace)(s:ι→Fin q)(t:Sector n):
    FixedSpeciesFermionic (fun j:ProbeIndex σ=>s j.1) (frozenSpeciesState F σ z s t) := by
  intro Y i j hij hs
  unfold frozenSpeciesState
  rw [joinMask_swap_free]
  have H:=simultaneous_fermionic_fixed_species F hF t s (joinMask σ (z,Y)) i.1 j.1
    (fun h=>hij (Subtype.ext h)) hs
  exact H

theorem frozen_mask_chart_C1 (σ:Mask ι)(z:AnchorIndex σ→PhysSpace):
    ContDiff ℝ 1 (fun Y:ProbeIndex σ→PhysSpace=>joinMask σ (z,Y)) := by
  rw [contDiff_pi]
  intro j
  by_cases hj:j∈anchorSet σ
  · have h:(fun Y:ProbeIndex σ→PhysSpace=>joinMask σ (z,Y) j)=fun _=>z ⟨j,hj⟩ :=
      funext fun Y=>joinMask_anchor σ (z,Y) ⟨j,hj⟩
    rw [h];exact contDiff_const
  · have h:(fun Y:ProbeIndex σ→PhysSpace=>joinMask σ (z,Y) j)=fun Y=>Y ⟨j,hj⟩ :=
      funext fun Y=>joinMask_probe σ (z,Y) ⟨j,hj⟩
    rw [h];exact contDiff_apply ℝ PhysSpace (⟨j,hj⟩:ProbeIndex σ)

theorem frozen_species_C1 {n q:ℕ}(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hF:ContDiff ℝ 1 F)(σ:Mask ι)(z:AnchorIndex σ→PhysSpace)(s:ι→Fin q)(t:Sector n):
    ContDiff ℝ 1 (frozenSpeciesState F σ z s t) := by
  unfold frozenSpeciesState
  have hG:ContDiff ℝ 1 (fun Y:ProbeIndex σ→PhysSpace=>F (joinMask σ (z,Y),t)):=
    hF.comp ((frozen_mask_chart_C1 σ z).prodMk contDiff_const)
  exact (EuclideanSpace.proj s).contDiff.comp hG

theorem frozen_species_compact {n q:ℕ}(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hc:HasCompactSupport F)(σ:Mask ι)(z:AnchorIndex σ→PhysSpace)(s:ι→Fin q)(t:Sector n):
    HasCompactSupport (frozenSpeciesState F σ z s t) := by
  let π:((ι→PhysSpace)×Sector n)→(ProbeIndex σ→PhysSpace):=fun X j=>X.1 j.1
  have hπ:Continuous π:=continuous_pi fun j=>(continuous_apply j.1).comp continuous_fst
  apply HasCompactSupport.of_support_subset_isCompact (hc.image hπ)
  intro Y hY
  refine ⟨(joinMask σ (z,Y),t),subset_tsupport _ ?_,?_⟩
  · by_contra H
    have h0:F (joinMask σ (z,Y),t)=0:=by simpa [Function.mem_support] using H
    exact hY (by simp [frozenSpeciesState,h0])
  · funext j
    exact joinMask_probe σ (z,Y) j

end NeutralFrohlichFock
