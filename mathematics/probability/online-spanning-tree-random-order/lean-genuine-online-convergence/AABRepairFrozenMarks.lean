import AABRepairActualStages

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical

theorem unitUniform_stage_time_mass {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    unitUniform (Ioc t s) = ENNReal.ofReal (s-t) := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Ioc]
  have h : Ioc t s ∩ Icc 0 1 = Ioc t s :=
    inter_eq_left.mpr (fun x hx => ⟨ht.trans hx.1.le,hx.2.trans hs⟩)
  rw [h,Real.volume_Ioc]

theorem suffixOfferLaw_stage_box {t s p : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : s ≤ 1) (ht1 : t < 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (suffixOfferLaw t).real (Ioc t s ×ˢ Iic p) = (s-t)*p/(1-t) := by
  have hm : MeasurableSet (Ioc t s ×ˢ Iic p) := measurableSet_Ioc.prod measurableSet_Iic
  have he : (Ioc t s ×ˢ Iic p) ∩ unseenOffer t = Ioc t s ×ˢ Iic p :=
    inter_eq_left.mpr (fun x hx => ⟨hx.1.1,mem_univ _⟩)
  rw [Measure.real,suffixOfferLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm,he,
    offerLaw,Measure.prod_prod,unitUniform_stage_time_mass ht hts hs,unitUniform_price_mass hp hp1,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le),ENNReal.toReal_ofReal (sub_nonneg.mpr hts),
    ENNReal.toReal_ofReal hp]
  ring

theorem independentTapeSuffixLaw_stage_box {E : Type*} [Fintype E] (e : E) {t s p : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) (ht1 : t < 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (independentTapeSuffixLaw t E).real {u | t < (u e).1 ∧ (u e).1 ≤ s ∧ (u e).2 ≤ p} =
      (s-t)*p/(1-t) := by
  letI : IsProbabilityMeasure (suffixOfferLaw t) := suffixOfferLaw_probability t ht ht1
  have he := measurePreserving_eval (fun _ : E => suffixOfferLaw t) e
  have hm : MeasurableSet (Ioc t s ×ˢ Iic p) := measurableSet_Ioc.prod measurableSet_Iic
  have h := Measure.map_apply (μ:=independentTapeSuffixLaw t E) he.measurable hm
  have hmap : (independentTapeSuffixLaw t E).map (fun u => u e) = suffixOfferLaw t := he.map_eq
  rw [hmap] at h
  have hset : {u : OfferSample E | t < (u e).1 ∧ (u e).1 ≤ s ∧ (u e).2 ≤ p} =
      (fun u : OfferSample E => u e) ⁻¹' (Ioc t s ×ˢ Iic p) := by
    ext u; exact and_assoc.symm
  rw [hset,Measure.real,← h]
  exact suffixOfferLaw_stage_box ht hts hs ht1 hp hp1

#print axioms independentTapeSuffixLaw_stage_box

variable {n : ℕ}

/-- Distinct oriented cut pairs refer to distinct physical unordered edges. -/
theorem canonicalCut_injective {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} :
    Function.Injective (fun x : cutFor G S =>
      canonicalCompleteEdge x.val.1 x.val.2 (G.ne_of_adj (Finset.mem_filter.mp x.prop).2)) := by
  classical
  have hd : Disjoint S Sᶜ := disjoint_compl_right
  let mapPair (p : cutFor G S) : S × (Sᶜ : Finset (Fin n)) :=
    let h := Finset.mem_product.mp (Finset.mem_filter.mp p.prop).1
    (⟨p.val.1,h.1⟩,⟨p.val.2,h.2⟩)
  have he (p : cutFor G S) :
      canonicalCompleteEdge p.val.1 p.val.2 (G.ne_of_adj (Finset.mem_filter.mp p.prop).2) =
      (cutEdgeEquiv hd (mapPair p)).val := by
    change _ = (orderedCutEdge hd (mapPair p)).val
    by_cases h : p.val.1 < p.val.2 <;> simp [canonicalCompleteEdge,orderedCutEdge,mapPair,h]
  intro p q hpq
  change canonicalCompleteEdge p.val.1 p.val.2 _ = canonicalCompleteEdge q.val.1 q.val.2 _ at hpq
  rw [he p,he q] at hpq
  have h := (cutEdgeEquiv hd).injective (Subtype.ext hpq)
  exact Subtype.ext (Prod.ext (congrArg (fun x : S × (Sᶜ : Finset (Fin n)) => x.1.val) h)
    (congrArg (fun x : S × (Sᶜ : Finset (Fin n)) => x.2.val) h))

theorem independentTapeSuffixLaw_cut_mark_absence {t s p : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    iIndepSet (fun x : cutFor G S =>
      {u : OfferSample (CompleteEdge n) | t < (u (canonicalCompleteEdge x.val.1 x.val.2
        (G.ne_of_adj (Finset.mem_filter.mp x.prop).2))).1 ∧
        (u (canonicalCompleteEdge x.val.1 x.val.2
          (G.ne_of_adj (Finset.mem_filter.mp x.prop).2))).1 ≤ s ∧
        (u (canonicalCompleteEdge x.val.1 x.val.2
          (G.ne_of_adj (Finset.mem_filter.mp x.prop).2))).2 ≤ p}ᶜ)
      (independentTapeSuffixLaw t (CompleteEdge n)) := by
  classical
  letI : IsProbabilityMeasure (suffixOfferLaw t) := suffixOfferLaw_probability t ht ht1
  let g (x : cutFor G S) := canonicalCompleteEdge x.val.1 x.val.2
    (G.ne_of_adj (Finset.mem_filter.mp x.prop).2)
  let B : Set MeasuredOffer := (Ioc t s ×ˢ Iic p)ᶜ
  have hB : MeasurableSet B := (measurableSet_Ioc.prod measurableSet_Iic).compl
  have h : iIndepFun (fun (e : CompleteEdge n) (u : OfferSample (CompleteEdge n)) => u e)
      (independentTapeSuffixLaw t (CompleteEdge n)) :=
    iIndepFun_pi (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have k := h.precomp (g:=g) canonicalCut_injective
  have hset (x : cutFor G S) :
      {u : OfferSample (CompleteEdge n) | t < (u (g x)).1 ∧
        (u (g x)).1 ≤ s ∧ (u (g x)).2 ≤ p}ᶜ = (fun u => u (g x)) ⁻¹' B := by
    ext u
    simp [B, and_assoc]
  simp_rw [show ∀ x : cutFor G S, canonicalCompleteEdge x.val.1 x.val.2
    (G.ne_of_adj (Finset.mem_filter.mp x.prop).2) = g x from fun _ => rfl, hset]
  apply (iIndepSet_iff_meas_biInter (fun x => hB.preimage (measurable_pi_apply (g x)))).2
  intro I
  exact k.measure_inter_preimage_eq_mul (sets := fun _ => B) I (fun _ _ => hB)

#print axioms independentTapeSuffixLaw_cut_mark_absence

def actualFrozenMarks (t s p : ℝ) (e : Fin n × Fin n) : Set (OfferSample (CompleteEdge n)) :=
  if h : e.1 ≠ e.2 then
    {u | t < (u (canonicalCompleteEdge e.1 e.2 h)).1 ∧
      (u (canonicalCompleteEdge e.1 e.2 h)).1 ≤ s ∧
      (u (canonicalCompleteEdge e.1 e.2 h)).2 ≤ p}
  else ∅

theorem actualFrozenMarks_meas (t s p : ℝ) (e : Fin n × Fin n) :
    MeasurableSet (actualFrozenMarks t s p e) := by
  unfold actualFrozenMarks
  split
  · rename_i h
    have hm : MeasurableSet (Ioc t s ×ˢ Iic p) := measurableSet_Ioc.prod measurableSet_Iic
    convert (hm.preimage (show Measurable (fun u : OfferSample (CompleteEdge n) => u (canonicalCompleteEdge e.1 e.2 h)) from measurable_pi_apply _)) using 1
    ext u; exact and_assoc.symm
  · exact MeasurableSet.empty

theorem actualFrozenMarks_real {t s p : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) (ht1 : t < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (u : OfferSample (CompleteEdge n))
    (e : Fin n × Fin n) (he : (repairUnseenGraph t u).Adj e.1 e.2) :
    (independentTapeSuffixLaw t (CompleteEdge n)).real (actualFrozenMarks t s p e) =
      (s-t)*p/(1-t) := by
  rw [actualFrozenMarks, dif_pos ((repairUnseenGraph t u).ne_of_adj he)]
  exact independentTapeSuffixLaw_stage_box _ ht hts hs ht1 hp hp1

theorem actualFrozenMarks_indep {t s p : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (G : SimpleGraph (Fin n)) (b : Fin n → Bool) :
    iIndepSet (fun x : unseenCut G b => (actualFrozenMarks t s p x.val)ᶜ)
      (independentTapeSuffixLaw t (CompleteEdge n)) := by
  rw [cut_as_left]
  have H := independentTapeSuffixLaw_cut_mark_absence (s:=s) (p:=p) ht ht1 (leftSide b) G
  convert H using 1
  funext x
  rw [actualFrozenMarks, dif_pos (G.ne_of_adj (Finset.mem_filter.mp x.prop).2)]

theorem actualFrozenMarks_in_offers {t s p : ℝ} (hp : 0 ≤ p)
    (u y : OfferSample (CompleteEdge n)) (e : Fin n × Fin n)
    (he : (repairUnseenGraph t u).Adj e.1 e.2)
    (hy : y ∈ actualFrozenMarks t s p e) :
    ∃ o ∈ (repairStageOffers t s p (refillUnseenTape t (u,y))).map PaidOffer.offer,
      o.cheap=true ∧ ((o.x=e.1 ∧ o.y=e.2) ∨ (o.x=e.2 ∧ o.y=e.1)) := by
  let hne := (repairUnseenGraph t u).ne_of_adj he
  let k := canonicalCompleteEdge e.1 e.2 hne
  have hu : t < (u k).1 := (repairUnseenGraph_edges t u _ _ hne).mp he
  have hy' : t < (y k).1 ∧ (y k).1 ≤ s ∧ (y k).2 ≤ p := by
    rw [actualFrozenMarks, dif_pos hne] at hy
    exact hy
  let z := refillUnseenTape t (u,y)
  have hz : z k = y k := by
    unfold z refillUnseenTape replaceUnseenCoordinate
    exact if_pos ⟨hu,mem_univ _⟩
  have hc : boundedRepairWeight (z k).2 ≤ p := by
    rw [hz]
    exact max_le hp ((min_le_right _ _).trans hy'.2.2)
  refine ⟨completeEdgeOffer k true,?_,rfl,?_⟩
  · unfold repairStageOffers
    apply List.mem_map.mpr
    refine ⟨repairPaidOffer z (fun i => decide (boundedRepairWeight (z i).2 ≤ p)) k,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨k,?_,rfl⟩
      simp only [List.mem_filter, mem_sortedOfferEdges, true_and, decide_eq_true_eq]
      change t < (z k).1 ∧ (z k).1 ≤ s
      rw [hz]
      exact ⟨hy'.1, hy'.2.1⟩
    · simp [repairPaidOffer,hc]
  · change (k.val.1=e.1 ∧ k.val.2=e.2) ∨ (k.val.1=e.2 ∧ k.val.2=e.1)
    by_cases h : e.1 < e.2 <;> simp [k,canonicalCompleteEdge,h]

#print axioms actualFrozenMarks_indep
#print axioms actualFrozenMarks_in_offers
