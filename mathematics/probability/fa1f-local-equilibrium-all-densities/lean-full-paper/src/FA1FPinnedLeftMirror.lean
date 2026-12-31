import FA1FPinnedRightUniformGap
noncomputable section
open scoped BigOperators
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def reverseConfig {k : ℕ} (x : Fin k→Bool) : Fin k→Bool := fun i=>x i.rev

theorem reverseConfig_involutive {k : ℕ} : Function.Involutive (reverseConfig (k:=k)) := by
  intro x;funext i;simp [reverseConfig]

theorem reverseConfig_weight {k : ℕ} (q : ℝ) (x : Fin k→Bool) :
    productWeight (spinWeight q) k (reverseConfig x)=productWeight (spinWeight q) k x := by
  unfold productWeight
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun _=>rfl)

theorem reverseConfig_weightedMean {k : ℕ} (q : ℝ) (f : (Fin k→Bool)→ℝ) :
    weightedMean (productWeight (spinWeight q) k) (fun x=>f (reverseConfig x)) =
      weightedMean (productWeight (spinWeight q) k) f := by
  unfold weightedMean
  exact Fintype.sum_equiv reverseConfig_involutive.toPerm _ _ (fun x=>by
    change _ = productWeight (spinWeight q) k (reverseConfig x)*f (reverseConfig x)
    rw [reverseConfig_weight])

theorem reverseConfig_variance {k : ℕ} (q : ℝ) (f : (Fin k→Bool)→ℝ) :
    weightedVariance (productWeight (spinWeight q) k) (fun x=>f (reverseConfig x)) =
      weightedVariance (productWeight (spinWeight q) k) f := by
  unfold weightedVariance
  rw [reverseConfig_weightedMean]
  exact reverseConfig_weightedMean q (fun x=>(f x-weightedMean (productWeight (spinWeight q) k) f)^2)

def pinnedLeftEnabled {k : ℕ} (i : Fin k) (x : Fin k→Bool) : Prop :=
  i.val=0 ∨ ∃ j : Fin k,j.val+1=i.val ∧ x j=true

def pinnedLeftEdge {k : ℕ} (f : (Fin k→Bool)→ℝ) (i : Fin k) (x : Fin k→Bool) : ℝ :=
  if pinnedLeftEnabled i x then (f (toggle i x)-f x)^2 else 0

theorem pinnedLeftEdge_nonneg {k : ℕ} (f : (Fin k→Bool)→ℝ) (i : Fin k) (x : Fin k→Bool) :
    0≤pinnedLeftEdge f i x := by unfold pinnedLeftEdge;split <;> positivity

theorem reverseConfig_gate {k : ℕ} (i : Fin k) (x : Fin k→Bool) :
    pinnedRightEnabled i x ↔ pinnedLeftEnabled i.rev (reverseConfig x) := by
  unfold pinnedRightEnabled pinnedLeftEnabled
  constructor
  · rintro (h|⟨j,hj,hx⟩)
    · left;rw [Fin.val_rev];omega
    · right;refine ⟨j.rev,?_,?_⟩
      · simp only [Fin.val_rev];omega
      · simpa [reverseConfig] using hx
  · rintro (h|⟨j,hj,hx⟩)
    · left;rw [Fin.val_rev] at h;omega
    · right;refine ⟨j.rev,?_,hx⟩
      simp only [Fin.val_rev] at hj ⊢
      omega

theorem reverseConfig_toggle {k : ℕ} (i : Fin k) (x : Fin k→Bool) :
    reverseConfig (toggle i x)=toggle i.rev (reverseConfig x) := by
  funext j
  by_cases H : j=i.rev
  · subst j;simp [reverseConfig,toggle,Fin.rev_rev]
    rw [Fin.rev_rev,Function.update_self]
  · have E : j.rev≠i := fun h=>H (by rw [←h,Fin.rev_rev])
    simp [reverseConfig,toggle,H,E]

theorem reverseConfig_edge {k : ℕ} (f : (Fin k→Bool)→ℝ) (i : Fin k) (x : Fin k→Bool) :
    pinnedRightEdge (fun x=>f (reverseConfig x)) i x =
      pinnedLeftEdge f i.rev (reverseConfig x) := by
  unfold pinnedRightEdge pinnedLeftEdge
  rw [reverseConfig_gate]
  simp only [reverseConfig_toggle]

def pinnedLeftEdgeMean {k : ℕ} (q : ℝ) (f : (Fin k→Bool)→ℝ) (i : Fin k) : ℝ :=
  weightedMean (productWeight (spinWeight q) k) (pinnedLeftEdge f i)

theorem pinned_left_uniform_gap {q C : ℝ}
    (H : ∀ k (f : (Fin k→Bool)→ℝ),
      weightedVariance (productWeight (spinWeight q) k) f≤C*∑ i,pinnedEdgeMean q f i)
    (k : ℕ) (f : (Fin k→Bool)→ℝ) :
    weightedVariance (productWeight (spinWeight q) k) f≤C*∑ i,pinnedLeftEdgeMean q f i := by
  have K := H k (fun x=>f (reverseConfig x))
  rw [reverseConfig_variance] at K
  have E : ∑ i,pinnedEdgeMean q (fun x=>f (reverseConfig x)) i=∑ i,pinnedLeftEdgeMean q f i := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    unfold pinnedEdgeMean pinnedLeftEdgeMean
    change weightedMean _ (fun x=>pinnedRightEdge (fun x=>f (reverseConfig x)) i x)=weightedMean _ (pinnedLeftEdge f i.rev)
    simp_rw [reverseConfig_edge]
    exact reverseConfig_weightedMean q _
  rwa [E] at K

#print axioms reverseConfig_edge
#print axioms pinned_left_uniform_gap
end FA1FLine
