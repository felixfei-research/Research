import KlingerWalkerJoint
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal Topology
namespace PushyBethe
variable {b k : ℕ}

def walkEscapes (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (w : WalkerField b) : Prop :=
  ∀ L : ℕ,∀ᶠ n : ℕ in atTop,L≤(walkRun b W c n a w).length

theorem avoidance_implies_escape (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (a : Address) (ha:a∈W) (w : WalkerField b)
    (h:∀ x : Address,∀ᶠ n : ℕ in atTop,walkRun b W c n a w≠x) : walkEscapes b W c a w := by
  intro L
  have hh : ∀ᶠ n : ℕ in atTop,∀ x∈descBall (b+1) [] L,walkRun b W c n a w≠x := by
    exact (Filter.eventually_all_finset _).mpr (fun x hx=>h x)
  filter_upwards [hh] with n hn
  by_contra! hl
  exact hn _ (rooted_mem_descBall b L (hW.2.1 _ (walkRun_mem b W c n ha w)) hl.le) rfl

theorem finiteTree_not_escape (b : ℕ) (W : Set Address) (hfin:W.Finite)
    (c : WalkConvention) (a : Address) (ha:a∈W) (w : WalkerField b) : ¬walkEscapes b W c a w := by
  intro h
  let S:=hfin.toFinset
  obtain ⟨x,hx,hmax⟩:=Finset.exists_max_image S List.length ⟨a,hfin.mem_toFinset.mpr ha⟩
  obtain ⟨n,hn⟩:= (h (x.length+1)).exists
  have hh:=hmax _ (hfin.mem_toFinset.mpr (walkRun_mem b W c n ha w))
  omega

theorem conductiveTree_escapes (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (a : Address) (ha:a∈W) (h:UniformConductance b W) :
    ∀ᵐ w ∂walkerLaw b,walkEscapes b W c a w := by
  obtain ⟨K,hK,hg⟩:=h
  have hh:=noReturnForever_positive b W hW c hK hg
  have hp:0<(walkerLaw b (noReturnForever b W c)).toReal := lt_of_lt_of_le (by positivity) hh
  filter_upwards [walkEventuallyAvoidsEach b W hW c a ha hp] with w hw
  exact avoidance_implies_escape b W hW c a ha w hw

def walkRange (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (w : WalkerField b) : Set Address :=
  Set.range (fun n=>walkRun b W c n a w)

theorem finiteTree_range_exact (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W) (hfin:W.Finite)
    (c : WalkConvention) (a : Address) (ha:a∈W) :
    ∀ᵐ w ∂walkerLaw b,walkRange b W c a w=W := by
  have hh : ∀ᵐ w ∂walkerLaw b,∀ x : Address,x∈W→∃ n,walkRun b W c n a w=x := by
    rw [ae_all_iff]
    intro x
    by_cases hx:x∈W
    · filter_upwards [finiteTree_hits_each b W hW hfin c a x ha hx] with w hw; exact fun _=>hw
    · exact Filter.Eventually.of_forall fun w h=>False.elim (hx h)
  filter_upwards [hh] with w hw
  ext x
  exact ⟨by rintro ⟨n,rfl⟩; exact walkRun_mem b W c n ha w,hw x⟩

theorem escape_range_infinite (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address)
    (w : WalkerField b) (h:walkEscapes b W c a w) : ¬(walkRange b W c a w).Finite := by
  intro hf
  let S:=hf.toFinset
  obtain ⟨x,hx,hmax⟩:=Finset.exists_max_image S List.length ⟨a,hf.mem_toFinset.mpr ⟨0,rfl⟩⟩
  obtain ⟨n,hn⟩:= (h (x.length+1)).exists
  have hh:=hmax _ (hf.mem_toFinset.mpr ⟨n,rfl⟩)
  change (walkRun b W c n a w).length≤x.length at hh
  omega

#print axioms conductiveTree_escapes
#print axioms finiteTree_range_exact
#print axioms escape_range_infinite
end PushyBethe
