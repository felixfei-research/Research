import AABPredictableCompensation

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def priorOffers (t : ℝ) (u : OfferSample E) : OfferSample E :=
  fun i => if (u i).1 < t then u i else (2,0)

theorem prior_coordinate_past (t : ℝ) (i : E) :
    @Measurable _ _ (markedPast E t) _ (fun u : OfferSample E => priorOffers t u i) := by
  intro S hS
  let P : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => if z.1 < t then z else (2,0)) ⁻¹' S
  have hP : seenCensored t P := by
    constructor
    · apply MeasurableSet.preimage hS
      exact measurable_id.piecewise (measurableSet_lt measurable_fst measurable_const) measurable_const
    · by_cases h : (2,0) ∈ S
      · left
        intro z hz
        have hz' : ¬z.1 < t := not_lt_of_ge hz.1.le
        simpa [P,hz'] using h
      · right
        apply Set.disjoint_left.mpr
        intro z hz hzP
        have hz' : ¬z.1 < t := not_lt_of_ge hz.1.le
        exact h (by simpa [P,hz'] using hzP)
  apply MeasurableSpace.measurableSet_generateFrom
  let V : E → Set (ℝ × ℝ) := fun e => if e=i then P else univ
  refine ⟨V,fun e => ?_,?_⟩
  · by_cases he : e = i
    · simpa [V,he] using hP
    · simpa [V,he] using
        (show seenCensored t univ from ⟨MeasurableSet.univ,Or.inl (subset_univ _)⟩)
  · ext u
    change (u i ∈ P) ↔ _
    rw [mem_univ_pi]
    constructor
    · intro hu e
      by_cases he : e=i
      · subst e; simpa [V] using hu
      · simp [V,he]
    · intro hu
      simpa [V] using hu i

theorem prior_offers_past (t : ℝ) :
    @Measurable _ _ (markedPast E t) _ (priorOffers t : OfferSample E → OfferSample E) := by
  letI : MeasurableSpace (OfferSample E) := markedPast E t
  exact @measurable_pi_lambda _ _ _ (markedPast E t) _ _ (prior_coordinate_past t)

theorem prior_offers_left_locally_constant (u : OfferSample E) (t : ℝ) :
    ∃ d > 0, ∀ q, q ∈ Ioo (t-d) t → priorOffers q u = priorOffers t u := by
  have h (I : Finset E) : ∃ d > 0, ∀ q, q ∈ Ioo (t-d) t →
      ∀ i ∈ I, priorOffers q u i = priorOffers t u i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i I hI ih =>
      obtain ⟨d,hd,h⟩ := ih
      have he : ∃ c > 0, ∀ q, q ∈ Ioo (t-c) t → priorOffers q u i = priorOffers t u i := by
        by_cases hi : (u i).1 < t
        · refine ⟨t-(u i).1,sub_pos.mpr hi,fun q hq => ?_⟩
          have he : (u i).1 < q := by linarith [hq.1]
          simp [priorOffers,he,hi]
        · refine ⟨1,zero_lt_one,fun q hq => ?_⟩
          have he : ¬(u i).1 < q := fun hh => hi (hh.trans hq.2)
          simp [priorOffers,he,hi]
      obtain ⟨c,hc,h'⟩ := he
      refine ⟨min c d,lt_min hc hd,fun q hq j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h' q ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left c d) t) hq.1,hq.2⟩
      · exact h q ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_right c d) t) hq.1,hq.2⟩ j hj
  obtain ⟨d,hd,he⟩ := h Finset.univ
  exact ⟨d,hd, fun q hq => funext fun i => he q hq i (Finset.mem_univ i)⟩

def predictablePrior (h : ℝ) (z : OfferTest E) : OfferSample E :=
  if z.1 ∈ Ioc 0 h then priorOffers z.1 z.2.1 else fun _ => (2,0)

theorem observable_prior_predictable (h : ℝ) :
    @Measurable _ _ (offerPredictable E h) _ (predictablePrior h : OfferTest E → OfferSample E) := by
  let W : Set (OfferTest E) := Ioc 0 h ×ˢ (univ ×ˢ univ)
  have hW : MeasurableSet[offerPredictable E h] W :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨0,h,le_rfl,le_rfl,univ,univ,MeasurableSet.univ,MeasurableSet.univ,rfl⟩
  intro A hA
  let R (n : ℕ) (q : ℚ) : Set (OfferTest E) :=
    if (q:ℝ) < 0 then ∅ else
      Ioc (q:ℝ) (min h ((q:ℝ) + 1/((n:ℝ)+1))) ×ˢ (((priorOffers (q:ℝ)) ⁻¹' A) ×ˢ univ)
  have hR (n : ℕ) (q : ℚ) : MeasurableSet[offerPredictable E h] (R n q) := by
    by_cases hq : (q:ℝ) < 0
    · simp only [R,if_pos hq,MeasurableSet.empty]
    · simp only [R,if_neg hq]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨q,_,le_of_not_gt hq,min_le_left ..,_,univ,prior_offers_past _ hA,MeasurableSet.univ,rfl⟩
  let S := ⋂ n : ℕ, ⋃ q : ℚ, R n q
  have hS : MeasurableSet[offerPredictable E h] S :=
     MeasurableSet.iInter fun n => MeasurableSet.iUnion (hR n)
  have he : S = W ∩ (predictablePrior h : OfferTest E → OfferSample E) ⁻¹' A := by
    ext ⟨t,u,b⟩
    constructor
    · intro hz
      have get (n : ℕ) : ∃ q : ℚ, 0 ≤ (q:ℝ) ∧
          t ∈ Ioc (q:ℝ) (min h ((q:ℝ) + 1/((n:ℝ)+1))) ∧ priorOffers (q:ℝ) u ∈ A := by
        obtain ⟨q,hq⟩ := mem_iUnion.mp (mem_iInter.mp hz n)
        by_cases hq' : (q:ℝ) < 0
        · simp only [R,if_pos hq',notMem_empty] at hq
        · have hh := hq
          simp only [R,if_neg hq'] at hh
          exact ⟨q,le_of_not_gt hq',hh.1,hh.2.1⟩
      obtain ⟨q,hq,ht,_⟩ := get 0
      have htW : t ∈ Ioc 0 h := ⟨hq.trans_lt ht.1,ht.2.trans (min_le_left ..)⟩
      obtain ⟨d,hd,hl⟩ := prior_offers_left_locally_constant u t
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
      obtain ⟨r,_,ht',hr⟩ := get n
      have hlq : (r:ℝ) ∈ Ioo (t-d) t := ⟨by
        have ht2 := ht'.2.trans (min_le_right ..)
        linarith,ht'.1⟩
      refine ⟨⟨htW,mem_univ _,mem_univ _⟩,?_⟩
      change (if t ∈ Ioc 0 h then priorOffers t u else fun _ => (2,0)) ∈ A
      simpa only [if_pos htW,hl r hlq] using hr
    · rintro ⟨hw,hz⟩
      have htW : t ∈ Ioc 0 h := hw.1
      have htA : priorOffers t u ∈ A := by
        change (if t ∈ Ioc 0 h then priorOffers t u else fun _ => (2,0)) ∈ A at hz
        rwa [if_pos htW] at hz
      obtain ⟨d,hd,hl⟩ := prior_offers_left_locally_constant u t
      apply mem_iInter.mpr
      intro n
      let δ : ℝ := 1/((n:ℝ)+1)
      have hd' : 0 < δ := by dsimp [δ]; positivity
      have hl' : max 0 (max (t-d) (t-δ)) < t :=
        max_lt htW.1 (max_lt (sub_lt_self _ hd) (sub_lt_self _ hd'))
      obtain ⟨q,hle,hgt⟩ := exists_rat_btwn hl'
      have q0 : 0 ≤ (q:ℝ) := (le_max_left _ _).trans hle.le
      have qd : t-d < (q:ℝ) := ((le_max_left (t-d) (t-δ)).trans (le_max_right ..)).trans_lt hle
      have qδ : t-δ < (q:ℝ) := ((le_max_right (t-d) (t-δ)).trans (le_max_right ..)).trans_lt hle
      refine mem_iUnion.mpr ⟨q,?_⟩
      simp only [R,if_neg (not_lt_of_ge q0)]
      exact ⟨⟨hgt,le_min htW.2 (by change t ≤ (q:ℝ)+δ; linarith)⟩,
        by simpa [hl q ⟨qd,hgt⟩] using htA,mem_univ _⟩
  by_cases hdef : (fun _ : E => ((2,0) : ℝ × ℝ)) ∈ A
  · have hx : (predictablePrior h : OfferTest E → OfferSample E) ⁻¹' A = S ∪ Wᶜ := by
      rw [he]
      ext z
      change _ ↔ (_ ∧ _) ∨ _
      refine ⟨fun hz => ?_,fun hz => ?_⟩
      · by_cases h : z ∈ W
        · exact Or.inl ⟨h,hz⟩
        · exact Or.inr h
      · rcases hz with ⟨_,hz⟩ | hn
        · exact hz
        · have ht : z.1 ∉ Ioc 0 h := fun ht => hn ⟨ht,mem_univ _,mem_univ _⟩
          simpa [predictablePrior,ht] using hdef
    rw [hx]
    exact hS.union hW.compl
  · have hx : (predictablePrior h : OfferTest E → OfferSample E) ⁻¹' A = S := by
      rw [he]
      ext z
      change _ ↔ _ ∧ _
      refine ⟨fun hz => ⟨?_,hz⟩,fun hz => hz.2⟩
      by_contra hn
      have ht : z.1 ∉ Ioc 0 h := fun ht => hn ⟨ht,mem_univ _,mem_univ _⟩
      exact hdef (by simpa [predictablePrior,ht] using hz)
    rw [hx]
    exact hS

def predictableTime (h : ℝ) (z : OfferTest E) : ℝ :=
  if z.1 ∈ Ioc 0 h then z.1 else 0
def predictablePrice (h : ℝ) (z : OfferTest E) : ℝ :=
  if z.1 ∈ Ioc 0 h then z.2.2 else 0

theorem predictableTime_measurable (h : ℝ) :
    @Measurable _ _ (offerPredictable E h) _ (predictableTime h : OfferTest E → ℝ) := by
  let W : Set (OfferTest E) := Ioc 0 h ×ˢ (univ ×ˢ univ)
  have hW : MeasurableSet[offerPredictable E h] W :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨0,h,le_rfl,le_rfl,univ,univ,MeasurableSet.univ,MeasurableSet.univ,rfl⟩
  letI : MeasurableSpace (OfferTest E) := offerPredictable E h
  apply measurable_of_Iic
  intro a
  let S : Set (OfferTest E) := Ioc 0 (min h a) ×ˢ (univ ×ˢ univ)
  have hS : MeasurableSet[offerPredictable E h] S :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨0,min h a,le_rfl,min_le_left ..,univ,univ,MeasurableSet.univ,MeasurableSet.univ,rfl⟩
  by_cases ha : 0 ≤ a
  · have he : ((predictableTime h : OfferTest E → ℝ) ⁻¹' Iic a) = S ∪ Wᶜ := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 h
      · simp [predictableTime,hz,S,W,hz.1,hz.2]
      · simp [predictableTime,hz,S,W,ha]
    rw [he]
    exact hS.union hW.compl
  · have he : ((predictableTime h : OfferTest E → ℝ) ⁻¹' Iic a) = S := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 h
      · simp [predictableTime,hz,S,hz.1,hz.2]
      · simp [predictableTime,hz,S,ha]
        intro h0 h1
        exact False.elim (hz ⟨h0,h1⟩)
    rw [he]
    exact hS

theorem predictablePrice_measurable (h : ℝ) :
    @Measurable _ _ (offerPredictable E h) _ (predictablePrice h : OfferTest E → ℝ) := by
  let W : Set (OfferTest E) := Ioc 0 h ×ˢ (univ ×ˢ univ)
  have hW : MeasurableSet[offerPredictable E h] W :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨0,h,le_rfl,le_rfl,univ,univ,MeasurableSet.univ,MeasurableSet.univ,rfl⟩
  intro A hA
  let S : Set (OfferTest E) := Ioc 0 h ×ˢ (univ ×ˢ A)
  have hS : MeasurableSet[offerPredictable E h] S :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨0,h,le_rfl,le_rfl,univ,A,MeasurableSet.univ,hA,rfl⟩
  by_cases ha : (0:ℝ) ∈ A
  · have he : ((predictablePrice h : OfferTest E → ℝ) ⁻¹' A) = S ∪ Wᶜ := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 h <;> simp [predictablePrice,hz,S,W,ha]
    rw [he]
    exact hS.union hW.compl
  · have he : ((predictablePrice h : OfferTest E → ℝ) ⁻¹' A) = S := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 h <;> simp [predictablePrice,hz,S,ha]
    rw [he]
    exact hS

def replayPolicy (h : ℝ) (F : ℝ × (OfferSample E × ℝ) → ℝ) (z : OfferTest E) : ℝ :=
  F (predictableTime h z,predictablePrior h z,predictablePrice h z)

theorem replayPolicy_predictable (h : ℝ) (F : ℝ × (OfferSample E × ℝ) → ℝ)
    (hF : Measurable F) :
    @Measurable _ _ (offerPredictable E h) _ (replayPolicy h F) := by
  have ht := predictableTime_measurable (E:=E) h
  have hu := observable_prior_predictable (E:=E) h
  have hb := predictablePrice_measurable (E:=E) h
  letI : MeasurableSpace (OfferTest E) := offerPredictable E h
  exact hF.comp (ht.prodMk (hu.prodMk hb))

theorem actual_replay_policy_increment (e : E) {h t s : ℝ}
    (ht : 0 ≤ t) (hs : s ≤ h) (h0 : 0 ≤ h) (hh : h < 1)
    (C : Set (OfferSample E)) (hC : MeasurableSet[markedPast E t] C)
    (F : ℝ × (OfferSample E × ℝ) → ℝ) (hF : Measurable F) :
    (∫ z in Ioc t s ×ˢ (C ×ˢ (univ : Set ℝ)), replayPolicy h F z ∂graphArrivalMeasure e h) =
      ∫ z in Ioc t s ×ˢ (C ×ˢ (univ : Set ℝ)), replayPolicy h F z ∂hazardArrivalMeasure e h :=
  actual_conditional_predictable_increment e ht hs h0 hh C hC _
    (replayPolicy_predictable h F hF).stronglyMeasurable

#print axioms observable_prior_predictable
#print axioms actual_replay_policy_increment
end AABFluid
