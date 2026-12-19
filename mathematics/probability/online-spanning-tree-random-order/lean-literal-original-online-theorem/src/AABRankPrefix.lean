import AABRankDecode
open MeasureTheory ProbabilityTheory Set Function Finset Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid

def indexOf (E : Type*) [Fintype E] (p : Perm (Fintype.card E)) : E ≃ Fin (Fintype.card E) :=
  (edgeCod E).trans p.symm

def countBefore {E : Type*} [Fintype E] (t : ℝ) (u : OfferSample E) : ℕ :=
  (Finset.univ.filter fun e => (u e).1 < t).card

abbrev RankPast (E : Type*) := E → Bool × (ℕ × ℝ)

def rawRankPast {E : Type*} [Fintype E] (t : ℝ) (u : OfferSample E) : RankPast E :=
  fun e => if (u e).1 < t then (true,countBefore (u e).1 u,(u e).2) else (false,0,0)

def encodedRankPast {E : Type*} [Fintype E] (p : Perm (Fintype.card E))
    (w : Times (Fintype.card E)) (i : Fin (Fintype.card E)) : RankPast E :=
  fun e => if indexOf E p e < i then (true,(indexOf E p e).val,w (edgeCod E e)) else (false,0,0)

theorem decode_clock_lt_iff {E : Type*} [Fintype E] (z : Encoded (Fintype.card E))
    (hs : StrictMono z.1.2) (i : Fin (Fintype.card E)) (e : E) :
    (decode E z e).1 < z.1.2 i ↔ indexOf E z.1.1 e < i := hs.lt_iff_lt

theorem decode_countBefore {E : Type*} [Fintype E] (z : Encoded (Fintype.card E))
    (hs : StrictMono z.1.2) (i : Fin (Fintype.card E)) :
    countBefore (z.1.2 i) (decode E z : OfferSample E) = i.val := by
  let A := (Finset.univ.filter fun e : E => (decode E z e).1 < z.1.2 i)
  let B := (Finset.univ.filter fun j : Fin (Fintype.card E) => j < i)
  have h : A.map (indexOf E z.1.1).toEmbedding = B := by
    ext j
    simp only [A,B,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply,
      decode_clock_lt_iff z hs]
    exact ⟨fun ⟨e,he,he'⟩ => he' ▸ he,fun hj =>
      ⟨(indexOf E z.1.1).symm j, by simpa using hj, by simp⟩⟩
  change A.card = i.val
  rw [← Finset.card_map (f := (indexOf E z.1.1).toEmbedding) (s := A), h]
  have hB : B = Finset.Iio i := by ext j; simp [B]
  rw [hB]
  exact Fin.card_Iio i

theorem countBefore_prior {E : Type*} [Fintype E] (u : OfferSample E) {t a : ℝ}
    (ha : a ≤ t) (ht : t ≤ 1) :
    countBefore a (priorOffers t u) = countBefore a u := by
  unfold countBefore
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (u e).1 < t
  · simp [priorOffers,h]
  · have hA : ¬ ((u e).1 < a) := fun ha' => h (ha'.trans_le ha)
    have h2 : ¬ ((2:ℝ) < a) := by linarith
    simp [priorOffers,h,hA,h2]

theorem rankPast_decode {E : Type*} [Fintype E] (z : Encoded (Fintype.card E))
    (hs : StrictMono z.1.2) (i : Fin (Fintype.card E)) (ht : z.1.2 i ≤ 1) :
    rawRankPast (z.1.2 i) (priorOffers (z.1.2 i) (decode E z)) =
      encodedRankPast z.1.1 z.2 i := by
  funext e
  let t := z.1.2 i
  let u := decode E z
  have H : (u e).1 < t ↔ indexOf E z.1.1 e < i := decode_clock_lt_iff z hs i e
  by_cases h : (u e).1 < t
  · have hp := H.mp h
    have hprior : priorOffers t u e = u e := by simp [priorOffers,h]
    change (if (priorOffers t u e).1 < t then
      (true,countBefore (priorOffers t u e).1 (priorOffers t u),(priorOffers t u e).2) else (false,0,0)) = _
    rw [hprior, if_pos h, countBefore_prior u h.le ht]
    have hc : countBefore (u e).1 u = (indexOf E z.1.1 e).val := decode_countBefore z hs _
    rw [hc]
    simp [encodedRankPast,hp,u,decode,decodeFin]
  · have hp := H.not.mp h
    have hprior : priorOffers t u e = (2,0) := by simp [priorOffers,h]
    have h2 : ¬ (2 < t) := by linarith
    change (if (priorOffers t u e).1 < t then
      (true,countBefore (priorOffers t u e).1 (priorOffers t u),(priorOffers t u e).2) else (false,0,0)) = _
    rw [hprior,if_neg h2]
    simp [encodedRankPast,hp]
#print axioms rankPast_decode
end AABRank
