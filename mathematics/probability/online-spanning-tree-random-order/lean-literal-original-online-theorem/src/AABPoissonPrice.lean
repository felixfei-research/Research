import AABPoissonFluidStateLimit
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 750000
attribute [local irreducible] actualPoissonVirtualReplay strictMarkedHistory poissonThresholdPolicy
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def poissonPriceScore {n : ℕ} (K : ℕ) (M : ℝ) (A : PoissonVirtualRule n)
    (z : CheapPhysicalOffer n) (P : Finset (CheapPhysicalOffer n)) : ℝ :=
  let b := actualPoissonVirtualReplay K A P
  if z.2.2 ∈ Ioc 0 (M/n) ∧ b z.2.1.val.1 ≠ b z.2.1.val.2 ∧ A z P b = true then z.2.2 else 0

theorem poissonPriceScore_range {n : ℕ} (K : ℕ) {M : ℝ} (hM : 0≤M)
    (A : PoissonVirtualRule n) (z : CheapPhysicalOffer n) (P : Finset (CheapPhysicalOffer n)) :
    poissonPriceScore K M A z P ∈ Icc 0 (M/n) := by
  unfold poissonPriceScore
  dsimp only
  split
  · rename_i H
    exact ⟨H.1.1.le,H.1.2⟩
  · exact ⟨le_rfl,by positivity⟩

theorem poissonPriceScore_tape_measurable {n k : ℕ} (K : ℕ) (M : ℝ)
    (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A) :
    Measurable (fun p : CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n) =>
      poissonPriceScore K M A p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)) := by
  let X := CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n)
  let I (p : X) := markedFirstIndices Prod.fst p.2 p.1.1
  let b (p : X) := actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst p.2 p.1.1)
  have hb : Measurable b := (actualPoissonVirtualReplay_measurable K A hA).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hI (L : Finset (Fin k)) : MeasurableSet {p : X | I p=L} :=
    (poisson_first_indices_fibers_measurable L).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hp (L : Finset (Fin k)) : Measurable (fun p : X => A p.1 (L.image p.2) (b p)) :=
    (hA k L).comp (measurable_fst.prodMk (measurable_snd.prodMk hb))
  have hd := poisson_measurable_finite_choice I hI (fun L p => A p.1 (L.image p.2) (b p)) hp
  have hh : Measurable (fun p : X => A p.1 (strictMarkedHistory Prod.fst p.2 p.1.1) (b p)) := by
    simpa only [I,markedFirstIndices_image] using hd
  have hw : Measurable (fun p : X => p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have he : Measurable (fun p : X => p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hg : MeasurableSet {q : VirtualPartition n × CompleteEdge n | q.1 q.2.val.1≠q.1 q.2.val.2} :=
    (Set.to_countable _).measurableSet
  have hset : MeasurableSet {p : X | p.1.2.2∈Ioc 0 (M/n) ∧
      b p p.1.2.1.val.1 ≠ b p p.1.2.1.val.2 ∧ A p.1 (strictMarkedHistory Prod.fst p.2 p.1.1) (b p)=true} :=
    (measurableSet_Ioc.preimage hw).inter ((hg.preimage (hb.prodMk he)).inter
      ((measurableSet_singleton true).preimage hh))
  exact hw.piecewise hset measurable_const

def poissonPhysicalPriceFlux {n : ℕ} (K : ℕ) (M t : ℝ) (A : PoissonVirtualRule n)
    (P : Finset (CheapPhysicalOffer n)) : ℝ :=
  ∑ e : CompleteEdge n, ∫ w in Ioc 0 (M/n),poissonPriceScore K M A (t,e,w) P

theorem poissonPhysicalPriceFlux_exact {n K : ℕ} (hK : 1≤K)
    {M t : ℝ} (A : PoissonVirtualRule n) (P : Finset (CheapPhysicalOffer n)) :
    poissonPhysicalPriceFlux K M t A P =
      ∑ j : ActiveType K, ∑ e ∈ classEdges (actualPoissonVirtualReplay K A P) K j,
        ∫ w in Ioc 0 (M/n), w * poissonAcceptedMark (K:=K) A P t e w := by
  let b := actualPoissonVirtualReplay K A P
  let C := fun j : ActiveType K => classEdges b K j
  let F (e : CompleteEdge n) := ∫ w in Ioc 0 (M/n), w*poissonAcceptedMark (K:=K) A P t e w
  have hb := actualPoissonVirtualReplay_valid K hK A P
  have hprice (e : CompleteEdge n) :
      (∫ w in Ioc 0 (M/n), poissonPriceScore K M A (t,e,w) P) =
      ∑ j : ActiveType K,if e∈C j then F e else 0 := by
    by_cases he : b e.val.1=b e.val.2
    · have hne (j : ActiveType K) : e∉C j := classEdges_inactive_none b e he j
      simp [poissonPriceScore,b,← he,hne]
    · obtain ⟨j,hj,hu⟩ := classEdges_active_existsUnique b hb e he
      rw [Finset.sum_eq_single j]
      · rw [if_pos hj]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro w hw
        change (if w∈Ioc 0 (M/n) ∧ b e.val.1≠b e.val.2 ∧ A (t,e,w) P b=true then w else 0) =
          w*(if A (t,e,w) P b then 1 else 0)
        simp [hw,he]
      · intro q _ hq
        exact if_neg (fun hh => hq (hu q hh))
      · simp
  unfold poissonPhysicalPriceFlux
  simp_rw [hprice]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter,show (Finset.univ.filter (fun e : CompleteEdge n => e∈C j)) = C j by ext e; simp]

theorem poissonThreshold_cost_flux_exact {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (θ : ActiveType K→ℝ→ℝ) {M t : ℝ} (h0 : ∀ j,0≤θ j t) (h1 : ∀ j,θ j t≤M)
    (P : Finset (CheapPhysicalOffer n)) :
    poissonPhysicalPriceFlux K M t (poissonThresholdPolicy θ) P =
      ∑ j : ActiveType K,
        poissonClassRate (actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P) j * (θ j t)^2/2 := by
  rw [poissonPhysicalPriceFlux_exact hK]
  let b := actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P
  apply Finset.sum_congr rfl
  intro j _
  have H : (∑ e ∈ classEdges b K j, ∫ w in Ioc 0 (M/n),
      w*poissonAcceptedMark (K:=K) (poissonThresholdPolicy θ) P t e w) =
      ∑ _e ∈ classEdges b K j, (θ j t)^2/(2*(n:ℝ)^2) := by
    apply Finset.sum_congr rfl
    intro e he
    simp_rw [poissonThresholdPolicy_on_actual_class hK θ P t _ e j he]
    exact (physical_poisson_cutoff_integrals hn (h0 j) (h1 j)).2
  change (∑ e ∈ classEdges b K j, ∫ w in Ioc 0 (M/n),
      w*poissonAcceptedMark (K:=K) (poissonThresholdPolicy θ) P t e w) = _
  rw [H]
  simp only [Finset.sum_const,nsmul_eq_mul,poissonClassRate]
  ring

#print axioms poissonPriceScore_tape_measurable
#print axioms poissonThreshold_cost_flux_exact
end AABFluid
