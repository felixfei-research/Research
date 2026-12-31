import KlingerWalkerMaximum
noncomputable section
open Set Classical MeasureTheory
open scoped BigOperators ENNReal
namespace PushyBethe

def levelTarget (N : ℕ) : Set Address := {a | N≤a.length}

theorem treeVoltage_hit_exact (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (N : ℕ) (hN:0<N) {a : Address} (ha:a∈W) (hl:a.length≤N) :
    eventualHitBeforeProb b W c (levelTarget N) {[]} a=1-treeVoltage b W N a := by
  let P:=eventualHitBeforeProb b W c (levelTarget N) {[]}
  let V:=fun x=>1-treeVoltage b W N x
  have h0:P []=V [] := by
    simp only [P,V,treeVoltage_root,sub_self]
    exact eventualHitBeforeProb_failure b W c _ _ (by simp) (by simpa [levelTarget] using hN.ne')
  have hB : ∀ x∈W,N≤x.length→P x=V x := by
    intro x hx hl
    have hne:x≠[] := by intro he; rw [he] at hl; simp at hl; omega
    change P x=1-treeVoltage b W N x
    rw [treeVoltage_boundary b W N hne hl,sub_zero]
    exact eventualHitBeforeProb_success b W c _ _ hl
  have hH : ∀ x∈W,x≠[]→x.length<N→
      (P x=(∑ u : WalkerSeed b,P (walkNext b W c x u))/((b+1).factorial:ℝ)) ∧
      (V x=(∑ u : WalkerSeed b,V (walkNext b W c x u))/((b+1).factorial:ℝ)) := by
    intro x hx hn hl
    exact ⟨eventualHitBeforeProb_harmonic b W c _ _ x (by simpa [levelTarget] using hl) (by simpa using hn),
      (treeVoltage_harmonic b W hW c N hx hn hl).symm⟩
  have hdiff (f g : Address→ℝ) (hf : f []=g [])
      (hfg : ∀ x∈W,N≤x.length→f x=g x)
      (hfgH : ∀ x∈W,x≠[]→x.length<N→
       (f x=(∑ u : WalkerSeed b,f (walkNext b W c x u))/((b+1).factorial:ℝ)) ∧
       (g x=(∑ u : WalkerSeed b,g (walkNext b W c x u))/((b+1).factorial:ℝ))) :
      f a-g a≤0 := by
    apply tree_harmonic_nonpos b W hW c N (fun x=>f x-g x) _ _ _ a ha hl
    · linarith
    · intro x hx hl; change f x-g x≤0; rw [hfg x hx hl,sub_self]
    · intro x hx hn hl
      obtain ⟨he,hg⟩:=hfgH x hx hn hl
      simp only [Finset.sum_sub_distrib,sub_div]
      exact congrArg₂ (·-·) he hg
  have h1:=hdiff P V h0 hB hH
  have h2:=hdiff V P h0.symm (fun x hx hl=>(hB x hx hl).symm) (fun x hx hn hl=>(hH x hx hn hl).symm)
  change P a=V a
  linarith

theorem treeVoltage_hit_child (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (n : ℕ) {a : Address} (ha:a∈walkChildren b W []) :
    eventualHitBeforeProb b W c (levelTarget (n+1)) {[]} a=branchConductance b W n a := by
  have hl:=childAddress_length (show a∈childAddress (b+1) [] from (walkChildren_mem.mp ha).1)
  simp only [List.length_nil,zero_add] at hl
  rw [treeVoltage_hit_exact b W hW c (n+1) (by omega) (walkChildren_mem.mp ha).2 (by omega),
      treeVoltage_child b W (n+1) ha,treeVoltage_root]
  simp

#print axioms treeVoltage_hit_exact
#print axioms treeVoltage_hit_child
end PushyBethe
