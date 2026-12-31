import KlingerTreeVoltage
noncomputable section
open Set Classical MeasureTheory
open scoped BigOperators ENNReal
namespace PushyBethe

theorem rooted_mem_descBall (b N : ℕ) {a : Address} (ha:rootedAddress b a) (hl:a.length≤N) :
    a∈descBall (b+1) [] N := by
  refine descBall_mem.mpr ⟨a,hl,?_,by simp⟩
  intro j hj
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem hj
  have hh:=rootedAddress_regular ha i hi
  rw [he] at hh
  split_ifs at hh <;> omega

theorem walkNext_length_le (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address) (u : WalkerSeed b) :
    (walkNext b W c a u).length≤a.length+1 := by
  rcases walkNext_neighbor_or_hold b W c a u with hh|he
  · unfold treeNeighbors at hh
    split_ifs at hh with hn
    · exact (childAddress_length (show _∈childAddress _ a from hh)).le
    · rcases Finset.mem_insert.mp hh with h|h
      · rw [h]; have := parent_length hn; omega
      · exact (childAddress_length (show _∈childAddress _ a from h)).le
  · rw [he]; omega

theorem walkNext_parent_seed (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) {a : Address} (ha:a∈W) (hn:a≠[]) :
    ∃ u : WalkerSeed b,walkNext b W c a u=a.dropLast := by
  have hp : a.dropLast∈feasibleNeighbors b W a := by rw [feasibleNeighbors_parent b W hW ha hn]; simp
  have hne:a.dropLast≠a := by intro he; have h:=parent_length hn; rw [he] at h; omega
  by_contra! hh
  have he : {u : WalkerSeed b | walkNext b W c a u=a.dropLast}=∅ := by ext u; simp [hh]
  have h:=walkNext_transition b W c a a.dropLast hp hne
  rw [he,measure_empty] at h
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) h.symm

theorem tree_harmonic_nonpos (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (N : ℕ) (f : Address→ℝ)
    (h0:f []≤0) (hB:∀ a∈W,N≤a.length→f a≤0)
    (hH:∀ a∈W,a≠[]→a.length<N→f a=(∑ u : WalkerSeed b,f (walkNext b W c a u))/((b+1).factorial:ℝ)) :
    ∀ a∈W,a.length≤N→f a≤0 := by
  let S := (descBall (b+1) [] N).filter (fun x=>x∈W)
  have hm : ∀ x∈W,x.length≤N→x∈S :=
    fun x hx hl=>Finset.mem_filter.mpr ⟨rooted_mem_descBall b N (hW.2.1 x hx) hl,hx⟩
  have hS : S.Nonempty := ⟨[],hm [] hW.1 (by simp)⟩
  obtain ⟨x,hx,hmax⟩:=Finset.exists_max_image S f hS
  have hf : ∀ y∈W,y.length≤N→f y≤f x := fun y hy hl=>hmax y (hm y hy hl)
  by_contra! h
  obtain ⟨a,ha,hl,haa⟩:=h
  have hxpos:0<f x := haa.trans_le (hf a ha hl)
  have hprop : ∀ y∈W,y.length≤N→f y=f x→False := by
    intro y
    induction y using List.reverseRecOn with
    | nil => intro hy hl he; linarith
    | append_singleton ys j ih =>
      intro hy hl he
      let y : Address := ys++[j]
      have hn:y≠[] := by simp [y]
      have hlt:y.length<N := by
        by_contra! hh
        have := hB y hy hh
        change f y=f x at he
        linarith
      have hs : ∀ u : WalkerSeed b,f (walkNext b W c y u)≤f x :=
        fun u=>hf _ (walkNext_valid b W c hy u) (by have :=walkNext_length_le b W c y u; omega)
      have heq:=hH y hy hn hlt
      change f y=f x at he
      rw [he] at heq
      have hden:0<((b+1).factorial:ℝ) := by positivity
      have hsum : (∑ u : WalkerSeed b,(f x-f (walkNext b W c y u)))=0 := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
        simp only [Finset.card_univ,Fintype.card_fin]
        linarith [(eq_div_iff hden.ne').mp heq]
      obtain ⟨u,hu⟩:=walkNext_parent_seed b W hW c hy hn
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun u _=>sub_nonneg.mpr (hs u))).mp hsum u (Finset.mem_univ _)
      rw [hu] at hz
      have hyp:=hW.2.2 y hy _ (parent_prefix y)
      have hys : y.dropLast=ys := by simp [y]
      rw [hys] at hz hyp
      exact ih hyp (by simp [y] at hl; omega) (by linarith)
  exact hprop x (Finset.mem_filter.mp hx).2 (by simpa using descBall_length_le (Finset.mem_filter.mp hx).1) rfl

#print axioms tree_harmonic_nonpos
end PushyBethe
