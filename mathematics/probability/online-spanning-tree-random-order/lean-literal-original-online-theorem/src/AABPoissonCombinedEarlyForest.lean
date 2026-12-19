import AABPoissonCombinedRule
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem decodedCheapBuy_exact_physical {n : ℕ} (K : ℕ) (hK : 1≤K) (h M : ℝ)
    (A : PoissonVirtualRule n) (s : PoissonRectangleSample (CheapPhysicalOffer n))
    (z : CheapPhysicalOffer n) (hz : z∈earlyCheapRegion n h M) :
    let S := (List.ofFn s.2).toFinset
    let B := actualPoissonPhysicalReplay K A (S.filter (fun w => w.1<z.1))
    decodedCheapBuy K h M A (z,s) = true ↔ poissonPhysicalBuy K A S B.1 z := by
  let S := (List.ofFn s.2).toFinset
  have H : strictMarkedHistory Prod.fst s.2 z.1 = S.filter (fun w => w.1<z.1) := by
    ext w
    simp only [strictMarkedHistory,S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      List.mem_toFinset,List.mem_ofFn]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
  intro S' B
  have hS : S'=S := rfl
  have hPool := (actualPoissonPhysicalReplay_sound K hK A (S.filter (fun w => w.1<z.1))).2.2.2
  change poolPhysical K B.1 = _ at hPool
  unfold decodedCheapBuy poissonPriceScore poissonPhysicalBuy
  rw [decide_eq_true_eq,H,← hPool,hS]
  dsimp only
  by_cases ha : poolPhysical K B.1 z.2.1.val.1 ≠ poolPhysical K B.1 z.2.1.val.2 ∧
      A z (S.filter (fun w => w.1<z.1)) (poolPhysical K B.1) = true
  · simp [ha,hz.1,hz.2,hz.2.1,ha.1,ha.2]
  · simp [ha,hz.2,and_comm]
    tauto

theorem actualPoissonPhysicalReplay_prefix {n : ℕ} (K : ℕ) (A : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (t : ℝ) :
    actualPoissonPhysicalReplay K A (S.filter (fun z => z.1<t)) =
      ((poissonChronologicalOffers S).filter (fun z => z.1<t)).foldl
        (poissonPhysicalReplayStep K A S) (initialPartition n,⊥) := by
  unfold actualPoissonPhysicalReplay
  rw [poisson_chrono_filter]
  have H (L : List (CheapPhysicalOffer n))
      (b : VirtualPartition n × SimpleGraph (Fin n)) (hL : ∀ z∈L,z.1<t) :
      L.foldl (poissonPhysicalReplayStep K A (S.filter (fun w => w.1<t))) b =
      L.foldl (poissonPhysicalReplayStep K A S) b := by
    induction L generalizing b with
    | nil => rfl
    | cons z L ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun w hw => hL w (List.mem_cons_of_mem _ hw))]
      have hT : z.1<t := hL z List.mem_cons_self
      have HE : (S.filter (fun w => w.1<t)).filter (fun w => w.1<z.1) =
          S.filter (fun w => w.1<z.1) := by
        ext w
        simp only [Finset.mem_filter]
        exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,v.2.trans hT⟩,v.2⟩⟩
      simp only [poissonPhysicalReplayStep,poissonPhysicalBuy,HE]
      split_ifs <;> rfl
  exact H _ _ (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2)

theorem strictHistory_filter_split {n : ℕ} (P L : List (CheapPhysicalOffer n))
    (z : CheapPhysicalOffer n) (hP : ∀ w∈P,w.1<z.1) (hL : ∀ w∈L,z.1≤w.1) :
    (P ++ z::L).filter (fun w => w.1<z.1) = P := by
  rw [List.filter_append,List.filter_eq_self.mpr (fun w hw => decide_eq_true (hP w hw))]
  have H : (z::L).filter (fun w => w.1<z.1)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨hw,hh⟩ := List.mem_filter.mp hw
    rcases List.mem_cons.mp hw with rfl|hw
    · simpa using hh
    · exact (not_lt_of_ge (hL w hw)) (of_decide_eq_true hh)
  rw [H,List.append_nil]

theorem decodedCheapGraph_eq_physicalReplay {n : ℕ} (K : ℕ) (hK : 1≤K)
    (h M : ℝ) (A : PoissonVirtualRule n) (s : PoissonRectangleSample (CheapPhysicalOffer n))
    (hgood : ∀ i : Fin s.1,s.2 i∈earlyCheapRegion n h M)
    (ht : StrictMono (Prod.fst ∘ s.2)) :
    decodedCheapGraph K h M A s =
      (actualPoissonPhysicalReplay K A (List.ofFn s.2).toFinset).2 := by
  let W := List.ofFn s.2
  let S := W.toFinset
  have hsorted : W.Pairwise (fun x y => x.1<y.1) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa [W] using ht hij
  have hn : W.Nodup := List.nodup_ofFn_ofInjective (ht.injective.of_comp)
  have hsort : poissonChronologicalOffers S = W := by
    apply (List.toFinset_sort poissonChronoLe hn).mpr
    apply hsorted.imp
    intro z w hlt
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
  let step := poissonPhysicalReplayStep K A S
  let buy (z : CheapPhysicalOffer n) := decodedCheapBuy K h M A (z,s)
  let addEdge (G : SimpleGraph (Fin n)) (e : CompleteEdge n) :=
    G ⊔ singletonEdge e.val.1 e.val.2
  have H (L P : List (CheapPhysicalOffer n)) (hW : W=P++L) :
      (L.foldl step (P.foldl step (initialPartition n,⊥))).2 =
        ((L.filter buy).map (fun z => z.2.1)).foldl addEdge
          ((P.foldl step (initialPartition n,⊥)).2) := by
    induction L generalizing P with
    | nil => rfl
    | cons z zs ih =>
      let B := P.foldl step (initialPartition n,⊥)
      have hA : ∀ w∈P,w.1<z.1 := by
        have HH := (List.pairwise_append.mp (hW ▸ hsorted)).2.2
        exact fun w hw => HH _ hw _ List.mem_cons_self
      have hB : ∀ w∈zs,z.1≤w.1 := by
        have HH : (z::zs).Pairwise (fun x y : CheapPhysicalOffer n => x.1<y.1) :=
          (List.pairwise_append.mp (hW ▸ hsorted)).2.1
        exact fun w hw => ((List.pairwise_cons.mp HH).1 w hw).le
      have hBP : actualPoissonPhysicalReplay K A (S.filter (fun w => w.1<z.1))=B := by
        rw [actualPoissonPhysicalReplay_prefix,hsort,hW,strictHistory_filter_split P zs z hA hB]
      have hz : z∈earlyCheapRegion n h M := by
        have hzW : z∈W := hW.symm ▸ List.mem_append_right _ List.mem_cons_self
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp hzW
        exact hi ▸ hgood i
      have hb := decodedCheapBuy_exact_physical K hK h M A s z hz
      change buy z=true ↔ poissonPhysicalBuy K A S
        (actualPoissonPhysicalReplay K A (S.filter (fun w => w.1<z.1))).1 z at hb
      rw [hBP] at hb
      have hW' : W=(P++[z])++zs := by simpa [List.append_assoc] using hW
      have Hrec := ih (P++[z]) hW'
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at Hrec
      change (zs.foldl step (step B z)).2 = _ at Hrec
      simp only [List.foldl_cons]
      rw [Hrec]
      by_cases hbuy : buy z=true
      · have hbuy' := hb.mp hbuy
        simp only [List.filter_cons,hbuy,if_true,List.map_cons,List.foldl_cons]
        congr 1
        simp [step,poissonPhysicalReplayStep,hbuy',addEdge,B]
      · have hbuy' : ¬poissonPhysicalBuy K A S B.1 z := fun hh => hbuy (hb.mpr hh)
        simp only [List.filter_cons,hbuy,if_false]
        congr 1
        simp [step,poissonPhysicalReplayStep,hbuy',B]
  have HH := H W [] (by simp)
  simp only [List.foldl_nil] at HH
  unfold decodedCheapGraph selectedGraph actualPoissonPhysicalReplay
  rw [hsort]
  exact HH.symm

theorem decodedCheapGraph_forest_and_residual {n K : ℕ} (hK : 1≤K)
    (h M : ℝ) (A : PoissonVirtualRule n) (s : PoissonRectangleSample (CheapPhysicalOffer n))
    (hgood : ∀ i : Fin s.1,s.2 i∈earlyCheapRegion n h M)
    (ht : StrictMono (Prod.fst ∘ s.2)) :
    let S := (List.ofFn s.2).toFinset
    let G := decodedCheapGraph K h M A s
    G.IsAcyclic ∧ residual G ≤
      (virtualComponentCount (actualPoissonVirtualReplay K A S):ℝ)-1 + n/(K+1:ℕ) := by
  dsimp only
  rw [decodedCheapGraph_eq_physicalReplay K hK h M A s hgood ht]
  exact ⟨(actualPoissonPhysicalReplay_sound K hK A _).2.2.1,
    actualPoissonPhysicalReplay_residual K hK A _⟩

#print axioms decodedCheapGraph_forest_and_residual
#print axioms decodedCheapGraph_eq_physicalReplay
end AABFluid
