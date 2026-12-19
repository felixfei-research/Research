import AABPoissonCombinedEarlyLaw
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def physicalLateTime (η T : ℝ) : ℝ := 1-η*Real.exp (-T)

theorem physicalLateTime_lt_one {η : ℝ} (hη : 0<η) (T : ℝ) :
    physicalLateTime η T<1 := by
  unfold physicalLateTime
  linarith only [mul_pos hη (Real.exp_pos (-T))]

theorem physicalLateTime_monotone {η : ℝ} (hη : 0≤η) :
    Monotone (physicalLateTime η) := by
  intro s t hst
  unfold physicalLateTime
  have H := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hst)) hη
  linarith

def rawPhysicalRepairAtom {n : ℕ} (p : UnboundedPoissonTape n)
    (i : Σ j : ℕ, Fin (p j).1) : CheapPhysicalOffer n :=
  shiftedPoissonOffer i.1 ((p i.1).2 i.2)

theorem physicalRepairPast_finite {n : ℕ} (hn : 0<n) {η t : ℝ} (ht : t<1)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2) :
    Set.Finite {i | rawPhysicalRepairAtom p i ∈ physicalRepairAcceptWindow n η ∧
      (rawPhysicalRepairAtom p i).1<t} := by
  let I := repairStrictPastIndex η t p
  let e : I→Σ j : ℕ, Fin (p j).1 := fun i => ⟨i.1.val,i.2.val⟩
  have F : Set.Finite (Set.range e) := Set.finite_range e
  apply F.subset
  rintro ⟨j,i⟩ hi
  have H := physicalRepair_pastStripe_lt_cap hn ht (z:=(p j).2 i) hi.2 (hp j i) hi.1
  exact ⟨⟨⟨j,H⟩,⟨i,hi.1,hi.2⟩⟩,rfl⟩

def physicalRepairPastSet {n : ℕ} (hn : 0<n) {η t : ℝ} (ht : t<1)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2) : Finset (CheapPhysicalOffer n) :=
  (physicalRepairPast_finite hn (η:=η) ht p hp).toFinset.image (rawPhysicalRepairAtom p)

theorem physicalRepairPastSet_mem {n : ℕ} (hn : 0<n) {η t : ℝ} (ht : t<1)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2) (z : CheapPhysicalOffer n) :
    z∈physicalRepairPastSet hn (η:=η) ht p hp ↔
      z∈physicalRepairAcceptWindow n η ∧ z.1<t ∧ z∈Set.range (rawPhysicalRepairAtom p) := by
  unfold physicalRepairPastSet
  simp only [Finset.mem_image,Set.Finite.mem_toFinset,Set.mem_setOf_eq,Set.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi.1,hi.2,i,rfl⟩
  · rintro ⟨hw,ht',i,rfl⟩
    exact ⟨i,⟨hw,ht'⟩,rfl⟩

theorem actual_physical_repair_horizon_prefix {n : ℕ} (hn : 0<n)
    {η s t : ℝ} (hs : s<1) (ht : t<1) (hst : s≤t)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2) :
    let Ls := poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) hs p hp)
    let Lt := poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)
    ∃ B, Lt = Ls ++ B ∧ ∀ z∈B,0≤z.2.2 := by
  dsimp only
  let S := physicalRepairPastSet hn (η:=η) hs p hp
  let T := physicalRepairPastSet hn (η:=η) ht p hp
  have HE : S = T.filter (fun z => z.1<s) := by
    ext z
    simp only [S,T,physicalRepairPastSet_mem,Finset.mem_filter]
    exact ⟨fun H => ⟨⟨H.1,H.2.1.trans_le hst,H.2.2⟩,H.2.1⟩,
      fun H => ⟨H.1.1,H.2,H.1.2.2⟩⟩
  let L := poissonChronologicalOffers T
  have Hpair : L.Pairwise poissonChronoLe := Finset.sort_sorted _ _
  have H (X : List (CheapPhysicalOffer n)) (hx : X.Pairwise poissonChronoLe) :
      X = X.filter (fun z => z.1<s) ++ X.filter (fun z => decide (s≤z.1)) := by
    induction X with
    | nil => rfl
    | cons z X ih =>
      obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hx
      by_cases hz : z.1<s
      · simp only [List.filter_cons,decide_eq_true_eq,if_pos hz,if_neg (not_le_of_gt hz)]
        exact congrArg (List.cons z) (ih hb)
      · have HF : X.filter (fun z => z.1<s) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro w hw
          obtain ⟨hm,hh⟩ := List.mem_filter.mp hw
          exact hz ((poisson_chrono_le_clock (ha w hm)).trans_lt (of_decide_eq_true hh))
        simp only [List.filter_cons,decide_eq_true_eq,if_neg hz,if_pos (le_of_not_gt hz),HF,List.nil_append]
        have HH := ih hb
        rw [HF,List.nil_append] at HH
        exact congrArg (List.cons z) HH
  refine ⟨L.filter (fun z => decide (s≤z.1)),?_,?_⟩
  · change L = poissonChronologicalOffers S ++ _
    rw [HE,poisson_chrono_filter]
    exact H L Hpair
  · intro z hz
    have HZ : z∈T :=
      (Finset.mem_sort _).mp (List.mem_filter.mp hz).1
    exact ((physicalRepairPastSet_mem hn ht p hp z).mp HZ).1.2.2.1.le

theorem actual_physical_repair_replay_monotone {n : ℕ} (hn : 0<n)
    {η : ℝ} (hη : 0<η) (G : SimpleGraph (Fin n)) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2) :
    Monotone (fun T : ℝ => (repairChronoReplay (fun z => z.2.2) G
      (poissonChronologicalOffers (physicalRepairPastSet hn (η:=η)
        (physicalLateTime_lt_one hη T) p hp))).2) := by
  intro s t hst
  obtain ⟨B,e,hB⟩ := actual_physical_repair_horizon_prefix hn
    (physicalLateTime_lt_one hη s) (physicalLateTime_lt_one hη t)
    (physicalLateTime_monotone hη.le hst) p hp
  dsimp only
  rw [e,repairChronoReplay_append]
  exact le_add_of_nonneg_right (repairChronoReplay_cost_nonneg _ _ B hB)

theorem actual_physical_repair_stable_after_connected {n : ℕ} (hn : 0<n)
    {η : ℝ} (hη : 0<η) (G : SimpleGraph (Fin n)) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2) :
    let R (T : ℝ) := repairChronoReplay (fun z => z.2.2) G
      (poissonChronologicalOffers (physicalRepairPastSet hn (η:=η)
        (physicalLateTime_lt_one hη T) p hp))
    ∀ s t, s≤t → (R s).1.Connected → R t=R s := by
  dsimp only
  intro s t hst hG
  obtain ⟨B,e,_⟩ := actual_physical_repair_horizon_prefix hn
    (physicalLateTime_lt_one hη s) (physicalLateTime_lt_one hη t)
    (physicalLateTime_monotone hη.le hst) p hp
  rw [e,repairChronoReplay_append,repairChronoReplay_connected _ _ _ hG]
  exact Prod.ext rfl (add_zero _)
#print axioms actual_physical_repair_stable_after_connected
#print axioms actual_physical_repair_horizon_prefix
#print axioms actual_physical_repair_replay_monotone
end AABFluid
