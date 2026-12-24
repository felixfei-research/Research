import CommonHistoryTwoCopies

open Set MeasureTheory
open scoped BigOperators

namespace WindingTwoCopy

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev Times (k : ℕ) := Fin k→ℝ

def chronology {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : Times k) : Times k :=
  t ∘ σ

def chamber {k : ℕ} (σ : Equiv.Perm (Fin k)) : Set (Times k) :=
  {t | (∀ i,0<t i ∧ t i<1) ∧ StrictMono (chronology σ t)}

def orderedSimplex (k : ℕ) : Set (Times k) := chamber (Equiv.refl (Fin k))

def channelOrdered {k : ℕ} (c : Word k) (t : Times k) : Prop :=
  ∀ i j, i<j → c i=c j → t i<t j

def compatible {k : ℕ} (c : Word k) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∀ i j, i<j → c i=c j → σ.symm i<σ.symm j

def orderedChannelDomain {k : ℕ} (c : Word k) : Set (Times k) :=
  {t | (∀ i,0<t i ∧ t i<1) ∧ Function.Injective t ∧ channelOrdered c t}

theorem chamber_measurable {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MeasurableSet (chamber σ) := by
  have he : chamber σ =
      (⋂ i : Fin k,{t : Times k | 0<t i ∧ t i<1}) ∩
        (⋂ i : Fin k,⋂ j : Fin k, if i<j then {t : Times k | t (σ i)<t (σ j)} else univ) := by
    ext t
    constructor
    · intro h
      have hh : (∀ i,0<t i ∧ t i<1) ∧ StrictMono (chronology σ t) := h
      refine ⟨mem_iInter.mpr hh.1,mem_iInter.mpr fun i=>mem_iInter.mpr fun j=>?_⟩
      by_cases hij : i<j
      · exact (if_pos hij).symm ▸ hh.2 hij
      · simp [hij]
    · intro h
      refine ⟨mem_iInter.mp h.1,?_⟩
      intro i j hij
      have hh := mem_iInter.mp (mem_iInter.mp h.2 i) j
      simpa [hij,chronology] using hh
  rw [he]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i<j
    · simp only [if_pos hij]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · simp [hij]

theorem chamber_injective {k : ℕ} {σ : Equiv.Perm (Fin k)} {t : Times k}
    (ht : t∈chamber σ) : Function.Injective t := by
  have hh : StrictMono (chronology σ t) := ht.2
  intro i j hij
  have h := hh.injective (show chronology σ t (σ.symm i)=chronology σ t (σ.symm j) by
    simpa [chronology] using hij)
  exact σ.symm.injective h

theorem chamber_sort_eq {k : ℕ} {σ : Equiv.Perm (Fin k)} {t : Times k}
    (ht : t∈chamber σ) : Tuple.sort t=σ := by
  have hi := chamber_injective ht
  have he := Tuple.unique_monotone (Tuple.monotone_sort t) ht.2.monotone
  apply Equiv.ext
  intro i
  exact hi (congrFun he i)

theorem distinct_cube_in_chamber {k : ℕ} {t : Times k}
    (hb : ∀ i,0<t i ∧ t i<1) (hi : Function.Injective t) :
    t∈chamber (Tuple.sort t) := by
  refine ⟨hb,?_⟩
  intro i j hij
  have hm := Tuple.monotone_sort t hij.le
  have hneq : t (Tuple.sort t i) ≠ t (Tuple.sort t j) :=
    fun he=> (ne_of_lt hij) ((Tuple.sort t).injective (hi he))
  exact lt_of_le_of_ne hm hneq

theorem chamber_disjoint {k : ℕ} {σ τ : Equiv.Perm (Fin k)} (h : σ≠τ) :
    Disjoint (chamber σ) (chamber τ) := by
  apply Set.disjoint_left.mpr
  intro t hs ht
  exact h ((chamber_sort_eq hs).symm.trans (chamber_sort_eq ht))

theorem chamber_channel_iff {k : ℕ} (c : Word k) (σ : Equiv.Perm (Fin k))
    (t : Times k) (ht : t∈chamber σ) :
    channelOrdered c t ↔ compatible c σ := by
  have hm : StrictMono (chronology σ t) := ht.2
  have he (i j : Fin k) : t i<t j ↔ σ.symm i<σ.symm j := by
    have h := hm.lt_iff_lt (a := σ.symm i) (b := σ.symm j)
    simpa [chronology] using h
  constructor
  · intro h i j hij hc
    exact (he i j).mp (h i j hij hc)
  · intro h i j hij hc
    exact (he i j).mpr (h i j hij hc)

/-- Exact chronological partition of two independently ordered channels
on all distinct time tuples. A collision-null reduction for the ambient
product Lebesgue measure is separate. -/
theorem ordered_channel_partition {k : ℕ} (c : Word k) :
    orderedChannelDomain c = ⋃ σ : Equiv.Perm (Fin k), if compatible c σ then chamber σ else ∅ := by
  classical
  ext t
  constructor
  · intro ht
    have hs := distinct_cube_in_chamber ht.1 ht.2.1
    have hc := (chamber_channel_iff c _ t hs).mp ht.2.2
    exact mem_iUnion.mpr ⟨Tuple.sort t,by simp [hc,hs]⟩
  · intro ht
    obtain ⟨σ,hs⟩ := mem_iUnion.mp ht
    by_cases hc : compatible c σ
    · simp only [hc,if_true] at hs
      exact ⟨hs.1,chamber_injective hs,(chamber_channel_iff c σ t hs).mpr hc⟩
    · simp [hc] at hs

def chronoMeasEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) : Times k ≃ᵐ Times k :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin k=>ℝ) σ.symm

theorem chrono_equiv_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : Times k) :
    chronoMeasEquiv σ t=chronology σ t := by
  ext i
  simp [chronoMeasEquiv,chronology,MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]

theorem chronology_measurePreserving {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (chronoMeasEquiv σ) volume volume :=
  volume_measurePreserving_piCongrLeft _ σ.symm

theorem chamber_preimage_ordered {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (chronoMeasEquiv σ) ⁻¹' orderedSimplex k=chamber σ := by
  ext t
  rw [mem_preimage,chrono_equiv_apply]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      simpa [chronology] using h.1 (σ.symm i)
    · simpa [orderedSimplex,chamber,chronology] using h.2
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      exact h.1 (σ i)
    · simpa [chronology] using h.2

/-- Coordinate permutations preserve the actual product Lebesgue
measure. Every compatible interleaving contributes one simplex integral. -/
theorem actual_chamber_integral {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : Times k→ℝ) :
    (∫ t in chamber σ,F (chronology σ t))=∫ u in orderedSimplex k,F u := by
  have h := (chronology_measurePreserving σ).setIntegral_preimage_emb
    (chronoMeasEquiv σ).measurableEmbedding F (orderedSimplex k)
  rw [chamber_preimage_ordered] at h
  simpa only [chrono_equiv_apply] using h

def mergedIntegrand {k : ℕ} (F : Equiv.Perm (Fin k)→Times k→ℝ) (t : Times k) : ℝ :=
  F (Tuple.sort t) (chronology (Tuple.sort t) t)

theorem actual_merged_integral {k : ℕ} (c : Word k)
    (F : Equiv.Perm (Fin k)→Times k→ℝ)
    (hi : ∀ σ, compatible c σ → IntegrableOn (mergedIntegrand F) (chamber σ)) :
    (∫ t in orderedChannelDomain c,mergedIntegrand F t) =
      ∑ σ : Equiv.Perm (Fin k), if compatible c σ then
        (∫ t in orderedSimplex k,F σ t) else 0 := by
  classical
  let s := fun σ : Equiv.Perm (Fin k)=>if compatible c σ then chamber σ else ∅
  have hs (σ : Equiv.Perm (Fin k)) : MeasurableSet (s σ) := by
    unfold s
    split
    · exact chamber_measurable _
    · exact MeasurableSet.empty
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Equiv.Perm (Fin k)))) (fun a b=>Disjoint (s a) (s b)) := by
    intro σ _ τ _ hne
    unfold s
    split <;> split
    · exact chamber_disjoint hne
    · simp
    · simp
    · simp
  have hI (σ : Equiv.Perm (Fin k)) : IntegrableOn (mergedIntegrand F) (s σ) := by
    unfold s
    split
    · exact hi _ (by assumption)
    · simp
  have he := integral_biUnion_finset (f := mergedIntegrand F) Finset.univ
    (fun σ _=>hs σ) hd (fun σ _=>hI σ)
  rw [ordered_channel_partition]
  simp only [Finset.mem_univ,iUnion_true,s] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : compatible c σ
  · simp only [hσ,if_true]
    calc
      _=∫ t in chamber σ,F σ (chronology σ t) := by
        apply setIntegral_congr_fun (chamber_measurable σ)
        intro t ht
        simp [mergedIntegrand,chamber_sort_eq ht]
      _=_ := actual_chamber_integral σ _
  · simp [hσ]

end
end WindingTwoCopy
