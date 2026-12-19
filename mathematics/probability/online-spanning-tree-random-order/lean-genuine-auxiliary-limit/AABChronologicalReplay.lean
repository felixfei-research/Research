import AABVirtualJumpDelta
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1600000

variable {E : Type*} [Fintype E]

def edgeCod (E : Type*) [Fintype E] := Fintype.equivFin E

def offerClockKeys (u : OfferSample E) (i : Fin (Fintype.card E)) : ℝ ×ₗ Fin (Fintype.card E) :=
  toLex ((u ((edgeCod E).symm i)).1,i)

def offerPermutation (u : OfferSample E) : Equiv.Perm (Fin (Fintype.card E)) :=
  Tuple.sort (offerClockKeys u)

theorem offerClockKeys_inj (u : OfferSample E) : Function.Injective (offerClockKeys u) := by
  intro i j h
  exact congrArg (fun z : ℝ ×ₗ Fin (Fintype.card E) => (ofLex z).2) h

theorem offerOrder_perm_iff (p : Equiv.Perm (Fin (Fintype.card E))) (u : OfferSample E) :
    offerPermutation u = p ↔ StrictMono (offerClockKeys u ∘ p) := by
  constructor
  · rintro rfl
    exact (Tuple.monotone_sort (offerClockKeys u)).strictMono_of_injective
      ((offerClockKeys_inj u).comp (offerPermutation u).injective)
  · intro hp
    apply Equiv.ext
    intro i
    have h := Tuple.unique_monotone (Tuple.monotone_sort (offerClockKeys u)) hp.monotone
    exact offerClockKeys_inj u (congrFun h i)

theorem offerOrder_chamber_measurable (p : Equiv.Perm (Fin (Fintype.card E))) :
    MeasurableSet {u : OfferSample E | offerPermutation u = p} := by
  let time (i : Fin (Fintype.card E)) (u : OfferSample E) :=
    (u ((edgeCod E).symm (p i))).1
  have hm (i) : Measurable (time i) := measurable_fst.comp (measurable_pi_apply _)
  have he : {u : OfferSample E | offerPermutation u = p} =
      ⋂ i : Fin (Fintype.card E), ⋂ j : Fin (Fintype.card E), ⋂ (_ : i < j),
        {u | time i u < time j u ∨ time i u = time j u ∧ p i < p j} := by
    ext u
    simp only [mem_setOf_eq,mem_iInter,offerOrder_perm_iff,StrictMono,Function.comp_apply,
      offerClockKeys,Prod.Lex.toLex_lt_toLex,time]
  rw [he]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => (measurableSet_lt (hm i) (hm j)).union
      ((measurableSet_eq_fun (hm i) (hm j)).inter
        (show MeasurableSet { v : OfferSample E | p i < p j } from MeasurableSet.const _)))))

theorem measurable_of_offer_chambers {S : Type*} [MeasurableSpace S]
    (f : Equiv.Perm (Fin (Fintype.card E)) → OfferSample E → S)
    (hf : ∀ p, Measurable (f p)) : Measurable (fun u => f (offerPermutation u) u) := by
  intro A hA
  have he : (fun u => f (offerPermutation u) u) ⁻¹' A =
      ⋃ p, {u : OfferSample E | offerPermutation u = p} ∩ (f p) ⁻¹' A := by
    ext u
    simp only [Set.mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    exact ⟨fun hu => ⟨_,rfl,hu⟩,fun ⟨p,hp,hu⟩ => hp.symm ▸ hu⟩
  rw [he]
  exact MeasurableSet.iUnion fun p => (offerOrder_chamber_measurable p).inter (hf p hA)

def sortedOfferEdges (u : OfferSample E) : List E :=
  List.ofFn (fun i => (edgeCod E).symm (offerPermutation u i))

def sortedKeyOrder (u : OfferSample E) (a b : E) : Prop :=
  offerClockKeys u (edgeCod E a) < offerClockKeys u (edgeCod E b)

theorem sortedOfferEdges_order (u : OfferSample E) :
    (sortedOfferEdges u).Pairwise (sortedKeyOrder u) := by
  rw [sortedOfferEdges,List.pairwise_ofFn]
  intro i j hij
  unfold sortedKeyOrder
  simp only [Equiv.apply_symm_apply]
  exact (offerOrder_perm_iff (offerPermutation u) u).mp rfl hij

theorem mem_sortedOfferEdges (u : OfferSample E) (e : E) : e ∈ sortedOfferEdges u := by
  rw [sortedOfferEdges,List.mem_ofFn]
  exact ⟨(offerPermutation u).symm (edgeCod E e),by simp⟩

def prefixOfferEdges (u : OfferSample E) (t : ℝ) : List E :=
  (sortedOfferEdges u).filter (fun e => (u e).1 < t)

theorem mem_prefixOfferEdges (u : OfferSample E) (t : ℝ) (e : E) :
    e ∈ prefixOfferEdges u t ↔ (u e).1 < t := by
  simp [prefixOfferEdges,List.mem_filter,mem_sortedOfferEdges]

theorem prefixOfferEdges_restrict (u : OfferSample E) (a t : ℝ) (hat : a ≤ t)
    (ht : t ≤ 1) :
    prefixOfferEdges (priorOffers t u) a = prefixOfferEdges u a := by
  have H (e : E) : ((priorOffers t u) e).1 < a ↔ (u e).1 < a := by
    by_cases h : (u e).1 < t
    · simp [priorOffers,h]
    · have h1 : ¬(u e).1 < a := fun hh => h (hh.trans_le hat)
      have h2 : ¬(2:ℝ) < a := by linarith
      simp [priorOffers,h,h1,h2]
  have hm (e : E) : e ∈ prefixOfferEdges (priorOffers t u) a ↔ e ∈ prefixOfferEdges u a := by
    simp only [mem_prefixOfferEdges,H]
  have ho' (v : OfferSample E) : (prefixOfferEdges v a).Pairwise (sortedKeyOrder v) :=
    (sortedOfferEdges_order v).filter _
  have ho : (prefixOfferEdges (priorOffers t u) a).Pairwise (sortedKeyOrder u) := by
    refine (ho' _).imp_of_mem ?_
    intro x y hx hy hxy
    have ex : (u x).1 < t := ((mem_prefixOfferEdges _ _ _).mp ((hm x).mp hx)).trans_le hat
    have ey : (u y).1 < t := ((mem_prefixOfferEdges _ _ _).mp ((hm y).mp hy)).trans_le hat
    simpa [sortedKeyOrder,offerClockKeys,priorOffers,ex,ey] using hxy
  have hn (l : List E) (hl : l.Pairwise (sortedKeyOrder u)) : l.Nodup := by
    apply hl.imp
    intro x y h he
    subst y
    exact (lt_irrefl _) h
  exact List.Perm.eq_of_sorted (by intro i j _ _ hi hj; exact False.elim (lt_asymm hi hj))
    ho (ho' _) ((List.perm_ext_iff_of_nodup (hn _ ho) (hn _ (ho' _))).mpr hm)

#print axioms prefixOfferEdges_restrict
#print axioms measurable_of_offer_chambers
end AABFluid
