import KlingerWalkerVisits
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal Topology
namespace PushyBethe

theorem walkNext_feasible_seed (b : ℕ) (W : Set Address) (c : WalkConvention)
    {a y : Address} (hy:y∈feasibleNeighbors b W a) :
    ∃ u : WalkerSeed b,walkNext b W c a u=y := by
  by_cases h:y=a
  · have hc := chooseProposal_uniform b W c a y (chooseProposal_contains_feasible b W c a y hy)
    by_contra! hn
    have he : {u : WalkerSeed b | chooseProposal b W c a u=y}=∅ := by
      ext u; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro he
      exact hn u (by unfold walkNext; rw [if_pos (by rwa [he]),he])
    rw [he,measure_empty] at hc
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hc.symm
  · have hc:=walkNext_transition b W c a y hy h
    by_contra! hn
    have he : {u : WalkerSeed b | walkNext b W c a u=y}=∅ := by ext u; simp [hn]
    rw [he,measure_empty] at hc
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hc.symm

theorem finiteTree_harmonic_nonpos (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W) (hfin:W.Finite)
    (c : WalkConvention) (x : Address) (hx:x∈W) (f : Address→ℝ) (h0:f x≤0)
    (hH:∀ a∈W,a≠x→f a=(∑ u : WalkerSeed b,f (walkNext b W c a u))/((b+1).factorial:ℝ)) :
    ∀ a∈W,f a≤0 := by
  let S:=hfin.toFinset
  have hm : ∀ y,y∈S↔y∈W := fun y=>hfin.mem_toFinset
  obtain ⟨z,hz,hmax⟩:=Finset.exists_max_image S f ⟨x,(hm x).mpr hx⟩
  have hbound : ∀ y∈W,f y≤f z := fun y hy=>hmax y ((hm y).mpr hy)
  by_contra! hh
  obtain ⟨a,ha,hapos⟩:=hh
  have hzpos:0<f z:=hapos.trans_le (hbound a ha)
  have hprop : ∀ y∈W,f y=f z→∀ t∈feasibleNeighbors b W y,f t=f z := by
    intro y hy he t ht
    have hn:y≠x := by intro h; rw [h] at he; linarith
    have hs : ∀ u : WalkerSeed b,f (walkNext b W c y u)≤f z :=
      fun u=>hbound _ (walkNext_valid b W c hy u)
    have heq:=hH y hy hn
    rw [he] at heq
    have hden:0<((b+1).factorial:ℝ) := by positivity
    have hsum : (∑ u : WalkerSeed b,(f z-f (walkNext b W c y u)))=0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      simp only [Finset.card_univ,Fintype.card_fin]
      linarith [(eq_div_iff hden.ne').mp heq]
    obtain ⟨u,hu⟩:=walkNext_feasible_seed b W c ht
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun u _=>sub_nonneg.mpr (hs u))).mp hsum u (Finset.mem_univ _)
    rw [hu] at hh; linarith
  have hr : ∀ y∈W,f y=f z→f []=f z := by
    intro y
    induction y using List.reverseRecOn with
    | nil => intro _ h; exact h
    | append_singleton ys j ih =>
      intro hy he
      let y:Address:=ys++[j]
      have hn:y≠[]:=by simp [y]
      have hp:=hW.2.2 y hy _ (parent_prefix y)
      have ht : y.dropLast∈feasibleNeighbors b W y := by rw [feasibleNeighbors_parent b W hW hy hn]; exact Finset.mem_insert_self _ _
      have hval:=hprop y hy he _ ht
      have hs:y.dropLast=ys:=by simp [y]
      rw [hs] at hp hval
      exact ih hp hval
  have hroot:=hr z ((hm z).mp hz) rfl
  have hall : ∀ y∈W,f y=f z := by
    intro y
    induction y using List.reverseRecOn with
    | nil => intro _; exact hroot
    | append_singleton ys j ih =>
      intro hy
      let y:Address:=ys++[j]
      have hn:y≠[]:=by simp [y]
      have hp:=hW.2.2 y hy _ (parent_prefix y)
      have hs:y.dropLast=ys:=by simp [y]
      rw [hs] at hp
      have ht : y∈feasibleNeighbors b W ys := by
        apply Finset.mem_filter.mpr
        refine ⟨(treeAdjacent_eq_neighbors b ys y (hW.2.1 ys hp)).mp ?_,hy⟩
        exact Or.inl (childAddress_mem.mpr ⟨j,hW.2.1 y hy ys j [] (by simp [y]),rfl⟩)
      exact hprop ys hp (ih hp) y ht
  have :=hall x hx
  linarith

theorem finiteTree_hits_each (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W) (hfin:W.Finite)
    (c : WalkConvention) (a x : Address) (ha:a∈W) (hx:x∈W) :
    ∀ᵐ w ∂walkerLaw b,∃ n,walkRun b W c n a w=x := by
  let P:=eventualHitBeforeProb b W c {x} ∅
  have h0:P x=1 := eventualHitBeforeProb_success b W c _ _ (by simp)
  have hH : ∀ y∈W,y≠x→(1-P y)=(∑ u : WalkerSeed b,(1-P (walkNext b W c y u)))/((b+1).factorial:ℝ) := by
    intro y hy hn
    have hp:=eventualHitBeforeProb_harmonic b W c {x} ∅ y (by simpa using hn) (by simp)
    change P y=_ at hp
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    simp only [Finset.card_univ,Fintype.card_fin,mul_one]
    rw [sub_div,div_self (by positivity),←hp]
  have hh:=finiteTree_harmonic_nonpos b W hW hfin c x hx (fun y=>1-P y) (by linarith) hH a ha
  have hle:P a≤1 := by
    change (walkerLaw b _).toReal≤1
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp; exact prob_le_one)
  have hp:P a=1 := by dsimp at hh; linarith
  have he : eventualHitBefore b W c {x} ∅ a={w | ∃ n,walkRun b W c n a w=x} := by
    ext w; rw [eventualHitBefore_path]; simp
  have hme := eventualHitBefore_measurable b W c {x} ∅ a
  rw [he] at hme
  apply (ae_iff_measure_eq hme.nullMeasurableSet).mpr
  rw [←he,measure_univ]
  have htt := ENNReal.ofReal_toReal (measure_ne_top (walkerLaw b) (eventualHitBefore b W c {x} ∅ a))
  change (walkerLaw b (eventualHitBefore b W c {x} ∅ a)).toReal=1 at hp
  rw [hp,ENNReal.ofReal_one] at htt
  exact htt.symm

#print axioms finiteTree_harmonic_nonpos
#print axioms finiteTree_hits_each
end PushyBethe
