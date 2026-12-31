import KlingerWalkerLastVisit
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal Topology
namespace PushyBethe

theorem visit_parent_compare (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (a : Address) {x : Address} (hx:x∈W) (hn:x≠[]) (n : ℕ) :
    (((b+1).factorial:ℝ)⁻¹)*(walkerLaw b (walkVisit b W c a x n)).toReal ≤
      (walkerLaw b (walkVisit b W c a x.dropLast (n+1))).toReal := by
  let F : Address→Set (ℕ→WalkerSeed b) := fun y=>if y=x then univ else ∅
  let G : Address→Set (ℕ→WalkerSeed b) := fun y=>walkVisit b W c y x.dropLast 1
  have hF : ∀ y,MeasurableSet (F y) := by intro y; dsimp [F]; split_ifs <;> simp
  have hG : ∀ y,MeasurableSet (G y) := fun y=>walkAt_measurable _ _ _ _ _ _
  have h : ∀ y,(((b+1).factorial:ℝ)⁻¹)*(walkerLaw b (F y)).toReal≤(walkerLaw b (G y)).toReal := by
    intro y
    by_cases h:y=x
    · subst y
      simp only [F,if_pos rfl,measure_univ,ENNReal.toReal_one,mul_one]
      obtain ⟨u,hu⟩:=walkNext_parent_seed b W hW c hx hn
      have hsub : {w : ℕ→WalkerSeed b | w 0=u}⊆G x := by
        intro w hw; change walkRun b W c 1 x w=x.dropLast
        simpa [walkRun,show w 0=u from hw] using hu
      have he : walkerLaw b {w : ℕ→WalkerSeed b | w 0=u}=((b+1).factorial:ℝ≥0∞)⁻¹ := by
        rw [←walker_head_tail b,Measure.map_apply genericCons_measurable]
        · have he : genericCons ⁻¹' {w : ℕ→WalkerSeed b | w 0=u}={u} ×ˢ (univ : Set (ℕ→WalkerSeed b)) := by ext w; rcases w with ⟨s,t⟩; simp [genericCons]
          rw [he,Measure.prod_prod,measure_univ,mul_one,walkerSeed_singleton]
        · exact (measurableSet_singleton u).preimage (measurable_pi_apply 0)
      have hh:=ENNReal.toReal_mono (measure_ne_top (walkerLaw b) _) (measure_mono hsub)
      rw [he,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hh
      exact hh
    · simp [F,h,ENNReal.toReal_nonneg]
  have hh:=walkShiftProb_compare b W c F G hF hG _ h n a
  have heF : walkShiftEvent b W c F n a=walkVisit b W c a x n := by ext w; simp [F,walkShiftEvent,walkVisit]
  have heG : walkShiftEvent b W c G n a=walkVisit b W c a x.dropLast (n+1) := by
    ext w
    simp only [G,walkShiftEvent,walkVisit,mem_setOf_eq,walkRun_add]
  simpa only [walkShiftProb,heF,heG] using hh

theorem walkVisit_summable (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W) (c : WalkConvention)
    (a : Address) (h:(0:ℝ)<(walkerLaw b (noReturnForever b W c)).toReal) :
    ∀ x∈W,Summable fun n=>(walkerLaw b (walkVisit b W c a x n)).toReal := by
  intro x
  induction x using List.reverseRecOn with
  | nil => intro _; exact walkRootVisit_summable b W c a h
  | append_singleton xs j ih =>
    intro hx
    let x:Address:=xs++[j]
    have hn:x≠[] := by simp [x]
    have hp:=hW.2.2 x hx _ (parent_prefix x)
    have hxs:x.dropLast=xs := by simp [x]
    rw [hxs] at hp
    have hs:= (summable_nat_add_iff 1).mpr (ih hp)
    have hm:=hs.mul_left ((b+1).factorial:ℝ)
    apply Summable.of_nonneg_of_le (fun _=>ENNReal.toReal_nonneg) _ hm
    intro n
    have hh:=visit_parent_compare b W hW c a hx hn n
    rw [hxs] at hh
    have hden:0<((b+1).factorial:ℝ) := by positivity
    rw [←div_eq_inv_mul] at hh
    exact (div_le_iff₀ hden).mp hh |>.trans_eq (mul_comm _ _)

theorem walkEventuallyAvoidsEach (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W) (c : WalkConvention)
    (a : Address) (ha:a∈W) (h:(0:ℝ)<(walkerLaw b (noReturnForever b W c)).toReal) :
    ∀ᵐ w ∂walkerLaw b, ∀ x : Address,∀ᶠ n : ℕ in atTop,walkRun b W c n a w≠x := by
  rw [ae_all_iff]
  intro x
  by_cases hx:x∈W
  · have hs:=walkVisit_summable b W hW c a h x hx
    have he : (∑' n,walkerLaw b (walkVisit b W c a x n))≠⊤ := by
      have hh:=ENNReal.ofReal_tsum_of_nonneg (fun n=>ENNReal.toReal_nonneg (a:=walkerLaw b (walkVisit b W c a x n))) hs
      simp_rw [ENNReal.ofReal_toReal (measure_ne_top (walkerLaw b) _)] at hh
      rw [←hh]; exact ENNReal.ofReal_ne_top
    exact ae_eventually_not_mem he
  · exact Filter.Eventually.of_forall fun w=>Filter.Eventually.of_forall fun n he=>hx (he ▸ walkRun_mem b W c n ha w)

#print axioms walkVisit_summable
#print axioms walkEventuallyAvoidsEach
end PushyBethe
