import AABPoissonUnboundedOffers
import AABPoissonRegionLaw
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

abbrev PoissonHistoryQuery (n : ℕ) :=
  ℕ × {U : Set (CheapPhysicalOffer n) // MeasurableSet U}

def poissonStrictPastCounts {n : ℕ} (t : ℝ) (p : UnboundedPoissonTape n)
    (q : PoissonHistoryQuery n) : ℕ :=
  poissonTapeCount (q.2.val ∩ {z | z.1 < t}) (p q.1)

theorem poissonStrictPastCounts_measurable {n : ℕ} (t : ℝ) :
    Measurable (poissonStrictPastCounts (n:=n) t) :=
  measurable_pi_lambda _ fun q =>
    (poissonTapeCount_measurable _ (q.2.property.inter
      (measurableSet_lt measurable_fst measurable_const))).comp (measurable_pi_apply q.1)

def poissonCountFiltration {n : ℕ} (t : ℝ) : MeasurableSpace (UnboundedPoissonTape n) :=
  MeasurableSpace.comap (poissonStrictPastCounts t) inferInstance

theorem poissonCountFiltration_le {n : ℕ} (t : ℝ) :
    poissonCountFiltration (n:=n) t ≤ (inferInstance : MeasurableSpace (UnboundedPoissonTape n)) :=
  measurable_iff_comap_le.mp (poissonStrictPastCounts_measurable t)

theorem poissonCountFiltration_mono {n : ℕ} :
    Monotone (poissonCountFiltration (n:=n)) := by
  intro s t hst
  let Q (q : PoissonHistoryQuery n) : PoissonHistoryQuery n :=
    ⟨q.1, ⟨q.2.val ∩ {z | z.1 < s}, q.2.property.inter
      (measurableSet_lt measurable_fst measurable_const)⟩⟩
  let F : (PoissonHistoryQuery n → ℕ) → (PoissonHistoryQuery n → ℕ) :=
    fun h q => h (Q q)
  have hm : Measurable F := measurable_pi_lambda _ fun q => measurable_pi_apply (Q q)
  have E : poissonStrictPastCounts (n:=n) s = F ∘ poissonStrictPastCounts t := by
    funext p q
    unfold F poissonStrictPastCounts Q Function.comp
    congr 1
    ext z
    exact ⟨fun h => ⟨h, h.2.trans_le hst⟩, And.left⟩
  unfold poissonCountFiltration
  rw [E, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hm)

private theorem embedding_tape_length {X : Type*} [MeasurableSpace X] (k : ℕ) :
    MeasurableEmbedding (fun x : Fin k → X => (⟨k,x⟩ : PoissonRectangleSample X)) := by
  refine ⟨fun _ _ h => by cases h; rfl, poissonRectangleSigma_inclusion_measurable k, ?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet ((fun x : Fin j→X => (⟨j,x⟩ : PoissonRectangleSample X)) ⁻¹'
    ((fun x : Fin k→X => (⟨k,x⟩ : PoissonRectangleSample X)) '' s))
  by_cases h : j=k
  · subst j
    rw [Set.preimage_image_eq _ (show Function.Injective (fun x : Fin k → X =>
      (⟨k,x⟩ : PoissonRectangleSample X)) from fun _ _ h => by cases h; rfl)]
    exact hs
  · convert MeasurableSet.empty using 1
    ext a
    constructor
    · rintro ⟨b,hb,he⟩
      exact (h (congrArg Sigma.fst he).symm).elim
    · simp

theorem poissonTapeCount_joint_strict_measurable {X : Type*} [MeasurableSpace X]
    (U : Set X) (hU : MeasurableSet U) (clock : X→ℝ) (hc : Measurable clock) :
    Measurable (fun p : ℝ × PoissonRectangleSample X =>
      poissonTapeCount (U ∩ {z | clock z < p.1}) p.2) := by
  intro s hs
  let E (k : ℕ) : (ℝ × (Fin k→X)) → (ℝ × PoissonRectangleSample X) :=
    fun p => (p.1,⟨k,p.2⟩)
  have he (k : ℕ) : MeasurableEmbedding (E k) :=
    MeasurableEmbedding.id.prodMap (embedding_tape_length k)
  let c (k : ℕ) (p : ℝ × (Fin k→X)) := poissonTapeCount (U ∩ {z | clock z < p.1}) ⟨k,p.2⟩
  have hm (k : ℕ) : Measurable (c k) := by
    unfold c poissonTapeCount
    dsimp only
    simp_rw [Finset.card_filter]
    apply Finset.measurable_sum
    intro j _
    have hz : Measurable (fun p : ℝ × (Fin k→X) => p.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact measurable_const.piecewise
      ((hU.preimage hz).inter (measurableSet_lt (hc.comp hz) measurable_fst)) measurable_const
  have hs' : (fun p : ℝ × PoissonRectangleSample X =>
      poissonTapeCount (U ∩ {z | clock z < p.1}) p.2) ⁻¹' s =
      ⋃ k, E k '' ((c k) ⁻¹' s) := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨p.2.1,⟨(p.1,p.2.2),hp,by cases p with | mk t a => cases a; rfl⟩⟩
    · intro hp
      obtain ⟨k,a,ha,rfl⟩ := Set.mem_iUnion.mp hp
      exact ha
  rw [hs']
  exact MeasurableSet.iUnion (fun k => (he k).measurableSet_image.mpr ((hm k) hs))

theorem poissonStrictPastCounts_joint {n : ℕ} :
    Measurable (fun p : ℝ × UnboundedPoissonTape n => poissonStrictPastCounts p.1 p.2) :=
  measurable_pi_lambda _ fun q =>
    (poissonTapeCount_joint_strict_measurable q.2.val q.2.property Prod.fst measurable_fst).comp
      (measurable_fst.prodMk ((measurable_pi_apply q.1).comp measurable_snd))

/-- The deterministic-time information order of the same count-measurable tape. -/
def poissonNaturalCountFiltration (n : ℕ) : Filtration ℝ
    (inferInstance : MeasurableSpace (UnboundedPoissonTape n)) :=
  ⟨poissonCountFiltration,poissonCountFiltration_mono,poissonCountFiltration_le⟩

/-- A decision is a measurable function of the current physical offer and
the strict count history, with no ambient-tape input. -/
structure PoissonCountCausalRule (n : ℕ) where
  decide : CheapPhysicalOffer n × (PoissonHistoryQuery n → ℕ) → Bool
  measurable_decide : Measurable decide

def PoissonCountCausalRule.accepts {n : ℕ} (A : PoissonCountCausalRule n)
    (z : CheapPhysicalOffer n) (p : UnboundedPoissonTape n) : Bool :=
  A.decide (z, poissonStrictPastCounts z.1 p)

theorem PoissonCountCausalRule.accepts_measurable {n : ℕ} (A : PoissonCountCausalRule n) :
    Measurable (fun x : CheapPhysicalOffer n × UnboundedPoissonTape n => A.accepts x.1 x.2) :=
  A.measurable_decide.comp (measurable_fst.prodMk (poissonStrictPastCounts_joint.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

theorem PoissonCountCausalRule.accepts_congr {n : ℕ} (A : PoissonCountCausalRule n)
    (z : CheapPhysicalOffer n) {p p' : UnboundedPoissonTape n}
    (h : ∀ q, poissonStrictPastCounts z.1 p q = poissonStrictPastCounts z.1 p' q) :
    A.accepts z p = A.accepts z p' :=
  congrArg (fun h => A.decide (z,h)) (funext h)

#print axioms PoissonCountCausalRule.accepts_measurable
#print axioms poissonStrictPastCounts_joint
#print axioms poissonCountFiltration_mono
#print axioms poissonNaturalCountFiltration
end AABFluid
