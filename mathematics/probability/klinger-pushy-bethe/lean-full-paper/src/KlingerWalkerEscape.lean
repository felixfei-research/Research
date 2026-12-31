import KlingerWalkerMarkov
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal Topology
namespace PushyBethe

theorem walkRun_depth (b : ℕ) (W : Set Address) (c : WalkConvention) (n : ℕ)
    (a : Address) (w : ℕ→WalkerSeed b) : (walkRun b W c n a w).length≤a.length+n := by
  induction n with
  | zero => simp [walkRun]
  | succ n ih =>
    rw [walkRun_succ_end]
    have := walkNext_length_le b W c (walkRun b W c n a w) (w n)
    omega

def noReturnToRoot (b : ℕ) (W : Set Address) (c : WalkConvention) (T : ℕ) : Set (ℕ→WalkerSeed b) :=
  {w | ∀ i≤T,0 < i →walkRun b W c i [] w≠[]}

theorem walkAt_measurable (b : ℕ) (W : Set Address) (c : WalkConvention) (n : ℕ) (a x : Address) :
    MeasurableSet {w : ℕ→WalkerSeed b | walkRun b W c n a w=x} := by
  have he : {w : ℕ→WalkerSeed b | walkRun b W c n a w=x}=
      walkShiftEvent b W c (fun y=>if y=x then univ else ∅) n a := by
    ext w; simp [walkShiftEvent]
  rw [he]
  exact walkShiftEvent_measurable _ _ _ _ (by intro y; split_ifs <;> simp) _ _

theorem noReturnToRoot_measurable (b : ℕ) (W : Set Address) (c : WalkConvention) (T : ℕ) :
    MeasurableSet (noReturnToRoot b W c T) := by
  have he : noReturnToRoot b W c T=⋂ i : ℕ,if i≤T ∧ 0 < i then {w | walkRun b W c i [] w=[]}ᶜ else univ := by
    ext w; simp only [noReturnToRoot,mem_setOf_eq,mem_iInter]
    constructor
    · intro h i; split_ifs with hi; exact h i hi.1 hi.2; trivial
    · intro h i hi hip; simpa [hi,hip] using h i
  rw [he]
  exact MeasurableSet.iInter fun i=>by split_ifs; exact (walkAt_measurable b W c i [] []).compl; exact MeasurableSet.univ

def escapeBeforeReturn (b : ℕ) (W : Set Address) (c : WalkConvention) (n : ℕ) : Set (ℕ→WalkerSeed b) :=
  walkShiftEvent b W c (eventualHitBefore b W c (levelTarget (n+1)) {[]}) 1 []

theorem escapeBeforeReturn_prob (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (n : ℕ) :
    (walkerLaw b (escapeBeforeReturn b W c n)).toReal=
       rootConductance b W n/(proposalSet b W c []).card := by
  let F:=eventualHitBefore b W c (levelTarget (n+1)) {[]}
  let P:=eventualHitBeforeProb b W c (levelTarget (n+1)) {[]}
  change walkShiftProb b W c F 1 []=_
  rw [walkShiftProb_succ b W c F (eventualHitBefore_measurable _ _ _ _ _)]
  simp only [walkShiftProb,walkShiftEvent_zero]
  change (∑ u : WalkerSeed b,P (walkNext b W c [] u))/ _ = _
  rw [walker_defect_mean,feasibleNeighbors_root]
  have h0:P []=0 := eventualHitBeforeProb_failure b W c _ _ (by simp) (by simp [levelTarget])
  rw [h0,zero_add]
  simp only [sub_zero,rootConductance]
  congr 1
  exact Finset.sum_congr rfl fun y hy=>treeVoltage_hit_child b W hW c n hy

theorem escapeBeforeReturn_subset (b : ℕ) (W : Set Address) (c : WalkConvention) (n T : ℕ)
    (hn:T<n+1) : escapeBeforeReturn b W c n⊆noReturnToRoot b W c T := by
  intro w hw
  change (fun j=>w (1+j))∈eventualHitBefore b W c (levelTarget (n+1)) {[]}
      (walkRun b W c 1 [] w) at hw
  obtain ⟨j,hA,hB⟩:= (eventualHitBefore_path _ _ _ _ _ _ _).mp hw
  have he : n+1≤(walkRun b W c (1+j) [] w).length := by
    rw [walkRun_add]; exact hA
  have hd:=walkRun_depth b W c (1+j) [] w
  intro i hi hip
  have hij:i-1<j := by simp at hd; omega
  have hh:=hB (i-1) hij
  rwa [←walkRun_add,show 1+(i-1)=i by omega] at hh

def noReturnForever (b : ℕ) (W : Set Address) (c : WalkConvention) : Set (ℕ→WalkerSeed b) :=
  ⋂ T,noReturnToRoot b W c T

theorem noReturnForever_measurable (b : ℕ) (W : Set Address) (c : WalkConvention) :
    MeasurableSet (noReturnForever b W c) :=
  MeasurableSet.iInter (noReturnToRoot_measurable b W c)

theorem noReturnForever_positive (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) {K : ℝ} (hK:0<K) (hg:∀ n,K≤rootConductance b W n) :
    K/(b+1:ℝ)≤(walkerLaw b (noReturnForever b W c)).toReal := by
  have hT (T : ℕ) : K/(b+1:ℝ)≤(walkerLaw b (noReturnToRoot b W c T)).toReal := by
    have hh:=escapeBeforeReturn_prob b W hW c T
    have hden:0<((proposalSet b W c []).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (proposalSet_nonempty b W c [])
    have hle:((proposalSet b W c []).card:ℝ)≤b+1 := by exact_mod_cast proposalSet_card_le b W c []
    calc
      _ ≤ K/(proposalSet b W c []).card := div_le_div_of_nonneg_left hK.le hden hle
      _ ≤ rootConductance b W T/(proposalSet b W c []).card := div_le_div_of_nonneg_right (hg T) hden.le
      _ = _ := hh.symm
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (escapeBeforeReturn_subset b W c T T (by omega)))
  have ha : Antitone (noReturnToRoot b W c) := fun x y h w hw i hi hip=>hw i (hi.trans h) hip
  have ht : Tendsto (fun T=>(walkerLaw b (noReturnToRoot b W c T)).toReal) atTop
      (𝓝 (walkerLaw b (noReturnForever b W c)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
       (tendsto_measure_iInter_atTop (μ:=walkerLaw b) (fun T=>(noReturnToRoot_measurable b W c T).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩)
  exact ge_of_tendsto' ht hT

#print axioms escapeBeforeReturn_prob
#print axioms noReturnForever_positive
end PushyBethe
