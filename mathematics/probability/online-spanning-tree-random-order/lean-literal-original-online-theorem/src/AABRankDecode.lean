import AABRankRawLaw
open MeasureTheory ProbabilityTheory Set Function Finset Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid

abbrev Encoded (k : ℕ) := (Perm k × Times k) × Times k

def encodedLaw (k : ℕ) : Measure (Encoded k) :=
  ((rankLaw k).prod (sortedLaw k)).prod (clockLaw k)

def decodeFin {k : ℕ} (z : Encoded k) : OfferSample (Fin k) :=
  fun i => (z.1.2 (z.1.1.symm i), z.2 i)

theorem decodeFin_measurable (k : ℕ) : Measurable (decodeFin (k:=k)) := by
  let f (z : Perm k × (Times k × Times k)) := decodeFin ((z.1,z.2.1),z.2.2)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro p
    exact measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply (p.symm i)).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  let r (z : Encoded k) := (z.1.1,(z.1.2,z.2))
  have hr : Measurable r := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact hf.comp hr

theorem decodeFin_law (k : ℕ) : (encodedLaw k).map decodeFin = genuineMarkedArrival (Fin k) := by
  let f (x : Times k) := (rank x, sorted x)
  have hf : Measurable f := (rank_measurable k).prodMk (sorted_measurable k)
  have hmap : ((clockLaw k).map f).prod (clockLaw k) =
      ((clockLaw k).prod (clockLaw k)).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (clockLaw k) (clockLaw k) hf
      (measurable_id : Measurable (id : Times k → Times k))
  rw [encodedLaw, ← rank_sorted_joint, show (fun x : Times k => (rank x,sorted x)) = f by rfl,
    hmap, Measure.map_map (decodeFin_measurable k) (hf.prodMap measurable_id)]
  have h : (decodeFin ∘ Prod.map f id) = zipRaw (k:=k) := by
    funext z i
    simp [decodeFin,zipRaw,f,sorted]
  rw [h, zipRaw_law]

def decode (E : Type*) [Fintype E] (z : Encoded (Fintype.card E)) : OfferSample E :=
  fun i => decodeFin z (edgeCod E i)

theorem decode_measurable (E : Type*) [Fintype E] : Measurable (decode E) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (decodeFin_measurable _)

theorem decode_law (E : Type*) [Fintype E] :
    (encodedLaw (Fintype.card E)).map (decode E) = genuineMarkedArrival E := by
  let R := MeasurableEquiv.piCongrLeft (fun _ : E => ℝ × ℝ) (edgeCod E).symm
  have H := measurePreserving_piCongrLeft (fun _ : E => offerLaw) (edgeCod E).symm
  have hc : decode E = R ∘ decodeFin := by
    funext z i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : E => ℝ × ℝ)
      (edgeCod E).symm (decodeFin z) (edgeCod E i)
    simpa [R,decode] using h.symm
  rw [hc, ← Measure.map_map R.measurable (decodeFin_measurable _), decodeFin_law]
  exact H.map_eq

theorem decode_permutation (E : Type*) [Fintype E] (z : Encoded (Fintype.card E))
    (hs : StrictMono z.1.2) : offerPermutation (decode E z) = z.1.1 := by
  apply (offerOrder_perm_iff _ _).mpr
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex.mpr
  left
  simpa [offerClockKeys,decode,decodeFin] using hs hij

theorem decode_prefix_member (E : Type*) [Fintype E] (z : Encoded (Fintype.card E))
    (hs : StrictMono z.1.2) (i : Fin (Fintype.card E)) (e : E) :
    e ∈ prefixOfferEdges (decode E z) (z.1.2 i) ↔ z.1.1.symm (edgeCod E e) < i := by
  rw [mem_prefixOfferEdges]
  exact hs.lt_iff_lt
#print axioms decode_law
#print axioms decode_permutation
#print axioms decode_prefix_member
end AABRank
