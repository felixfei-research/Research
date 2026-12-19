import AABRepairJointPosterior

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1800000
abbrev MeasuredOffer := ℝ × ℝ
variable {E : Type*} [Fintype E]

def suffixOfferLaw (t : ℝ) : Measure MeasuredOffer :=
  (ENNReal.ofReal (1-t))⁻¹ • offerLaw.restrict (unseenOffer t)

theorem suffixOfferLaw_probability (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1) :
    IsProbabilityMeasure (suffixOfferLaw t) := by
  refine ⟨?_⟩
  unfold suffixOfferLaw
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,offer_unseen_mass ht0]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne' ENNReal.ofReal_ne_top

def concealPastCoordinate (t : ℝ) (x : MeasuredOffer) : MeasuredOffer :=
  if x ∈ unseenOffer t then (2,0) else x

def replaceUnseenCoordinate (t : ℝ) (z : MeasuredOffer × MeasuredOffer) : MeasuredOffer :=
  if z.1 ∈ unseenOffer t then z.2 else z.1

theorem unseenOffer_measurable (t : ℝ) : MeasurableSet (unseenOffer t) :=
  measurableSet_Ioi.prod MeasurableSet.univ

theorem concealPastCoordinate_measurable (t : ℝ) : Measurable (concealPastCoordinate t) :=
  measurable_const.piecewise (unseenOffer_measurable t) measurable_id

theorem replaceUnseenCoordinate_measurable (t : ℝ) : Measurable (replaceUnseenCoordinate t) :=
  measurable_snd.piecewise ((unseenOffer_measurable t).preimage measurable_fst) measurable_fst

theorem actual_coordinate_posterior_resampling (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1) :
    (offerLaw.prod (suffixOfferLaw t)).map
      (fun z => (concealPastCoordinate t z.1,replaceUnseenCoordinate t z)) =
      offerLaw.map (fun x => (concealPastCoordinate t x,x)) := by
  let ν := suffixOfferLaw t
  let U := unseenOffer t
  let V := ENNReal.ofReal (1-t)
  letI : IsProbabilityMeasure ν := suffixOfferLaw_probability t ht0 ht
  let f (z : MeasuredOffer × MeasuredOffer) := (concealPastCoordinate t z.1,replaceUnseenCoordinate t z)
  let g (x : MeasuredOffer) := (concealPastCoordinate t x,x)
  have hf : Measurable f :=
    ((concealPastCoordinate_measurable t).comp measurable_fst).prodMk (replaceUnseenCoordinate_measurable t)
  have hg : Measurable g := (concealPastCoordinate_measurable t).prodMk measurable_id
  have hU : MeasurableSet U := unseenOffer_measurable t
  have hV0 : V ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne'
  have hVtop : V ≠ ∞ := ENNReal.ofReal_ne_top
  change (offerLaw.prod ν).map f = offerLaw.map g
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hf (hA.prod hB),Measure.map_apply hg (hA.prod hB)]
  let T := Uᶜ ∩ A ∩ B
  have hT : MeasurableSet T := (hU.compl.inter hA).inter hB
  have hleft : f ⁻¹' (A ×ˢ B) = (T ×ˢ Set.univ) ∪ (if (2,0) ∈ A then U ×ˢ B else ∅) := by
    ext z
    by_cases hz : z.1 ∈ unseenOffer t <;>
      by_cases ha : (2,0) ∈ A <;>
      simp [f,concealPastCoordinate,replaceUnseenCoordinate,T,U,hz,ha] <;> tauto
  have hright : g ⁻¹' (A ×ˢ B) = T ∪ (if (2,0) ∈ A then U ∩ B else ∅) := by
    ext z
    by_cases hz : z ∈ unseenOffer t <;>
      by_cases ha : (2,0) ∈ A <;>
      simp [g,concealPastCoordinate,T,U,hz,ha] <;> tauto
  have hleft_dis : Disjoint (T ×ˢ (Set.univ : Set MeasuredOffer)) (U ×ˢ B) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact hz.1.1.1 hz'.1
  have hright_dis : Disjoint T (U ∩ B) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact hz.1.1 hz'.1
  rw [hleft,hright]
  by_cases ha : (2,0) ∈ A
  · rw [if_pos ha,if_pos ha,measure_union hleft_dis (hU.prod hB),measure_union hright_dis (hU.inter hB),
      Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one]
    have hν : ν B = V⁻¹ * offerLaw (U ∩ B) := by
      rw [show ν=V⁻¹ • offerLaw.restrict U from rfl,Measure.smul_apply,smul_eq_mul,
        Measure.restrict_apply hB,Set.inter_comm]
    rw [hν,show offerLaw U=V from offer_unseen_mass ht0,← mul_assoc,
      ENNReal.mul_inv_cancel hV0 hVtop,one_mul]
  · rw [if_neg ha,if_neg ha,Set.union_empty,Set.union_empty,Measure.prod_prod,measure_univ,mul_one]

theorem measure_pi_pair_coordinates
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.pi (fun _ : E => μ)).prod (Measure.pi (fun _ : E => ν))).map
        (fun z : (E → A) × (E → B) => fun e => (z.1 e,z.2 e)) =
      Measure.pi (fun _ : E => μ.prod ν) := by
  let f (z : (E → A) × (E → B)) (e : E) := (z.1 e,z.2 e)
  have hf : Measurable f := measurable_pi_lambda _ (fun e =>
    ((measurable_pi_apply e).comp measurable_fst).prodMk ((measurable_pi_apply e).comp measurable_snd))
  change ((Measure.pi (fun _ : E => μ)).prod (Measure.pi (fun _ : E => ν))).map f = _
  let C : E → Set (Set (A × B)) := fun _ => Set.image2 (· ×ˢ ·)
    {s : Set A | MeasurableSet s} {s : Set B | MeasurableSet s}
  have hp : ∀ e, IsPiSystem (C e) := fun _ => isPiSystem_prod
  have hgen : ∀ e, MeasurableSpace.generateFrom (C e) = (inferInstance : MeasurableSpace (A × B)) :=
    fun _ => generateFrom_prod
  have huniv : ∀ e, Set.univ ∈ C e := by
    intro e; exact ⟨Set.univ,MeasurableSet.univ,Set.univ,MeasurableSet.univ,Set.univ_prod_univ⟩
  have hs (e : E) : (μ.prod ν).FiniteSpanningSetsIn (C e) :=
    ⟨fun _ => Set.univ,fun _ => huniv e,fun _ => measure_lt_top _ _,Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr ⟨0,Set.mem_univ x⟩)⟩
  refine (Measure.pi_eq_generateFrom hgen hp hs ?_).symm
  intro V hV
  choose a ha b hb hab using hV
  have hfbox : f ⁻¹' (Set.univ.pi V) = (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,← hab,Set.mem_prod, f, forall_and]
  rw [Measure.map_apply hf (MeasurableSet.univ_pi (fun e => hab e ▸ (ha e).prod (hb e))),hfbox,
    Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [← hab,Measure.prod_prod]

#print axioms actual_coordinate_posterior_resampling

def independentTapeSuffixLaw (t : ℝ) (E : Type*) [Fintype E] : Measure (OfferSample E) :=
  Measure.pi (fun _ : E => suffixOfferLaw t)

def refillUnseenTape (t : ℝ) (z : OfferSample E × OfferSample E) : OfferSample E :=
  fun e => replaceUnseenCoordinate t (z.1 e,z.2 e)

theorem refillUnseenTape_measurable (t : ℝ) :
    Measurable (refillUnseenTape (E:=E) t) :=
  measurable_pi_lambda _ (fun e => (replaceUnseenCoordinate_measurable t).comp
    (((measurable_pi_apply e).comp measurable_fst).prodMk ((measurable_pi_apply e).comp measurable_snd)))

theorem actual_natural_past_suffix_resampling (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1) :
    ((genuineMarkedArrival E).prod (independentTapeSuffixLaw t E)).map
      (fun z => (currentOffers t z.1,refillUnseenTape t z)) =
      (genuineMarkedArrival E).map (fun x => (currentOffers t x,x)) := by
  let ν := suffixOfferLaw t
  letI : IsProbabilityMeasure ν := suffixOfferLaw_probability t ht0 ht
  let m := genuineMarkedArrival E
  let M := m.prod (independentTapeSuffixLaw t E)
  let q (z : OfferSample E × OfferSample E) (e : E) : MeasuredOffer × MeasuredOffer := (z.1 e,z.2 e)
  let f (z : MeasuredOffer × MeasuredOffer) := (concealPastCoordinate t z.1,replaceUnseenCoordinate t z)
  let g (x : MeasuredOffer) := (concealPastCoordinate t x,x)
  let Q (z : E → MeasuredOffer × MeasuredOffer) : OfferSample E × OfferSample E :=
    (fun e => (z e).1,fun e => (z e).2)
  have hq : Measurable q := measurable_pi_lambda _ (fun e =>
    ((measurable_pi_apply e).comp measurable_fst).prodMk ((measurable_pi_apply e).comp measurable_snd))
  have hf : Measurable f :=
    ((concealPastCoordinate_measurable t).comp measurable_fst).prodMk (replaceUnseenCoordinate_measurable t)
  have hg : Measurable g := (concealPastCoordinate_measurable t).prodMk measurable_id
  have hQ : Measurable Q :=
    (measurable_pi_lambda _ (fun e => measurable_fst.comp (measurable_pi_apply e))).prodMk
      (measurable_pi_lambda _ (fun e => measurable_snd.comp (measurable_pi_apply e)))
  have hEq (x : MeasuredOffer) : concealPastCoordinate t x = if x.1 ≤ t then x else (2,0) := by
    by_cases hx : x.1 ≤ t
    · have huv : x ∉ unseenOffer t := fun h => (not_lt_of_ge hx) h.1
      simp [concealPastCoordinate,huv,hx]
    · have huv : x ∈ unseenOffer t := ⟨lt_of_not_ge hx,Set.mem_univ _⟩
      simp [concealPastCoordinate,huv,hx]
  have hleft :
      (fun z => (currentOffers t z.1,refillUnseenTape t z)) = Q ∘ (fun z e => f (z e)) ∘ q := by
    funext z
    apply Prod.ext
    · funext e
      change currentOffers t z.1 e = concealPastCoordinate t (z.1 e)
      simp [currentOffers,hEq]
    · rfl
  have hright : (fun x : OfferSample E => (currentOffers t x,x)) = Q ∘ (fun x e => g (x e)) := by
    funext x
    apply Prod.ext
    · funext e
      change currentOffers t x e = concealPastCoordinate t (x e)
      simp [currentOffers,hEq]
    · rfl
  have hMq : M.map q = Measure.pi (fun _ : E => offerLaw.prod ν) :=
    measure_pi_pair_coordinates (E:=E) offerLaw ν
  have hmf : Measurable (fun z : E → MeasuredOffer × MeasuredOffer => fun e : E => f (z e)) :=
    measurable_pi_lambda _ (fun e => hf.comp (measurable_pi_apply e))
  have hmg : Measurable (fun z : OfferSample E => fun e : E => g (z e)) :=
    measurable_pi_lambda _ (fun e => hg.comp (measurable_pi_apply e))
  have h0 : M.map (fun z => (currentOffers t z.1,refillUnseenTape t z)) =
      (Measure.pi (fun _ : E => (offerLaw.prod ν).map f)).map Q := by
    rw [hleft,← Measure.map_map hQ (hmf.comp hq),
      ← Measure.map_map hmf hq,hMq,
      Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  have h1 : m.map (fun x => (currentOffers t x,x)) =
      (Measure.pi (fun _ : E => offerLaw.map g)).map Q := by
    rw [hright,← Measure.map_map hQ hmg]
    unfold m genuineMarkedArrival
    rw [Measure.pi_map_pi (fun _ => hg.aemeasurable)]
  change M.map (fun z => (currentOffers t z.1,refillUnseenTape t z)) =
    m.map (fun x => (currentOffers t x,x))
  rw [h0,h1]
  exact congrArg (fun p : Measure (MeasuredOffer × MeasuredOffer) => 
    (Measure.pi (fun _ : E => p)).map Q) (actual_coordinate_posterior_resampling t ht0 ht)

theorem genuine_frozen_suffix_tower {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1)
    (f : OfferSample E × OfferSample E → ℝ) (hf : Measurable f) :
    (∫ u,f (currentOffers t u,u) ∂genuineMarkedArrival E) =
    ∫ z,f (currentOffers t z.1,refillUnseenTape t z)
      ∂((genuineMarkedArrival E).prod (independentTapeSuffixLaw t E)) := by
  have hcur : Measurable (currentOffers (E:=E) t) :=
    (current_offers_past (E:=E) t).mono (markedPast_le t) le_rfl
  have hl : Measurable (fun u : OfferSample E => (currentOffers t u,u)) := hcur.prodMk measurable_id
  have hr : Measurable (fun z : OfferSample E × OfferSample E =>
      (currentOffers t z.1,refillUnseenTape t z)) :=
    (hcur.comp measurable_fst).prodMk (refillUnseenTape_measurable t)
  rw [← integral_map hl.aemeasurable hf.aestronglyMeasurable,
      ← integral_map hr.aemeasurable hf.aestronglyMeasurable,
      actual_natural_past_suffix_resampling t ht0 ht]

#print axioms genuine_frozen_suffix_tower
