import GinibreEdgeMaxMarkReference
import GinibreEdgeMaxMarkFubiniBox
import GinibreEdgeMaxMarkBoxLimit

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 4200000

def edgeMarkSlice (S : Set (ℝ × ℝ)) (v : ℝ) : Set ℝ := {u | (u,v) ∈ S}

lemma edgeMarkSlice_measurable (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (v : ℝ) :
    MeasurableSet (edgeMarkSlice S v) := (measurable_id.prodMk measurable_const) hS

lemma edgeMarkSlice_prob_eq (a U v : ℝ) (ha : 0 < a) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hb : ∀ p ∈ S, p.1 ∈ Icc (0:ℝ) U) :
    edgeFubiniMarkWeight (volume.restrict (Icc 0 U)) a (edgeVoidWeight S) v =
      -((edgeExpMeasure a).real (edgeMarkSlice S v):ℂ) := by
  let A := edgeMarkSlice S v
  have hA : MeasurableSet A := edgeMarkSlice_measurable S hS v
  have hsub : A ⊆ Icc (0:ℝ) U := fun x hx => hb (x,v) hx
  have he (u : ℝ) : edgeVoidWeight S (u,v)*edgeMarkDensity a u =
      A.indicator (fun u => -(edgeMarkDensity a u)) u := by
    by_cases h : (u,v) ∈ S <;> simp [edgeVoidWeight,A,edgeMarkSlice,h]
  unfold edgeFubiniMarkWeight
  simp_rw [he]
  rw [integral_indicator hA,Measure.restrict_restrict hA,inter_eq_left.mpr hsub,integral_neg]
  congr 1
  unfold edgeMarkDensity edgeExpMeasure Measure.real
  rw [integral_complex_ofReal,withDensity_apply _ hA,Measure.restrict_restrict hA]
  have hr : (volume : Measure ℝ).restrict A = volume.restrict (A ∩ Ioi 0) := by
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu
    apply propext
    change u ∈ A ↔ u ∈ A ∧ 0 < u
    exact and_iff_left_of_imp (fun h => lt_of_le_of_ne (hsub h).1 (Ne.symm hu)) |>.symm
  rw [hr]
  have hInt : IntegrableOn (fun u : ℝ => 2*a*Real.exp (-2*a*u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -2*a) (by linarith) 0).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.mono_set inter_subset_right)
      (Eventually.of_forall (by intro; positivity)),ENNReal.toReal_ofReal
      (integral_nonneg (by intro; positivity))]

lemma edgeAiryMarksPoints_goodTop_measurable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {K : ℝ → ℝ → ℂ} {F₂ : ℝ → ℝ} (D : EdgeUnmarkedAiryStripData ν K F₂)
    (s : ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (t q : ℝ) :
    MeasurableSet {z | edgeGoodTopWithin (edgeAiryMarksPoints D s z) B t q} := by
  let pts := edgeAiryMarksPoints D s
  let xpt (i : ℕ) (z : Ω × (ℕ → ℝ)) := (z.2 i,D.height s i z.1)
  let Alive (i : ℕ) := {z : Ω × (ℕ → ℝ) | i < D.count s z.1 ∧ xpt i z ∈ B}
  have hAl (i : ℕ) : MeasurableSet (Alive i) :=
    (measurableSet_lt measurable_const ((D.count_measurable s).comp measurable_fst)).inter
      ((((measurable_pi_apply i).comp measurable_snd).prodMk
        ((D.height_measurable s i).comp measurable_fst)) hB)
  have he : {z | edgeGoodTopWithin (pts z) B t q} =
      ⋃ i : ℕ, Alive i ∩ {z | D.height s i z.1 ≤ t} ∩ {z | z.2 i ≤ q} ∩
        ⋂ j : ℕ, (Alive j)ᶜ ∪ {z | D.height s j z.1 ≤ D.height s i z.1} := by
    ext z
    simp only [edgeGoodTopWithin,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_union,
      Set.mem_inter_iff,Set.mem_compl_iff,pts,edgeAiryMarksPoints,Alive,xpt]
    constructor
    · rintro ⟨p,⟨⟨i,hi,rfl⟩,hp⟩,ht,hq,hm⟩
      refine ⟨i,⟨⟨⟨hi,hp⟩,ht⟩,hq⟩,fun j => ?_⟩
      by_cases hj : j < D.count s z.1 ∧ (z.2 j,D.height s j z.1) ∈ B
      · exact Or.inr (hm _ ⟨⟨j,hj.1,rfl⟩,hj.2⟩)
      · exact Or.inl hj
    · rintro ⟨i,⟨⟨⟨hi,hp⟩,ht⟩,hq⟩,hm⟩
      refine ⟨_,⟨⟨i,hi,rfl⟩,hp⟩,ht,hq,?_⟩
      rintro p ⟨⟨j,hj,rfl⟩,hp'⟩
      exact (hm j).resolve_left (fun hn => hn ⟨hj,hp'⟩)
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  apply (((hAl i).inter (measurableSet_le ((D.height_measurable s i).comp measurable_fst)
    measurable_const)).inter (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      measurable_const)).inter
  exact MeasurableSet.iInter (fun j => (hAl j).compl.union
    (measurableSet_le ((D.height_measurable s j).comp measurable_fst)
      ((D.height_measurable s i).comp measurable_fst)))

theorem edgeAiryMarked_reference_box {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ)
    (D : EdgeUnmarkedAiryStripData ν K F₂) (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2)
    (a s U V : ℝ) (ha : 0 < a) :
    EdgeBoxTopReference (ν.prod (edgeExpMarks a ha)) (edgeAiryMarksPoints D s) K a
      (edgeStripWindow s U V) := by
  let μ := edgeExpMarks a ha
  let E := edgeExpMeasure a
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha
  letI : IsProbabilityMeasure E := edgeExpMeasure_prob a ha
  let pts := edgeAiryMarksPoints D s
  let B := edgeStripWindow s U V
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  refine ⟨?_,?_,?_⟩
  · intro S hS hSB
    let A := {z : Ω × (ℕ → ℝ) | Disjoint (pts z) S}
    have hA : MeasurableSet A := edgeAiryMarksPoints_measurable_nohit D s S hS
    refine ⟨hA,?_⟩
    let w (v : ℝ) : ℂ := -((E.real (edgeMarkSlice S v):ℝ):ℂ)
    have hw : Measurable w := by
      unfold w Measure.real edgeMarkSlice
      exact (Complex.continuous_ofReal.measurable.comp
        ((measurable_measure_prodMk_right (μ := E) hS).ennreal_toReal)).neg
    have hwb (v : ℝ) : ‖w v‖ ≤ 1 := by
      unfold w
      rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hw0 (v : ℝ) (hv : v ∉ Icc s V) : w v = 0 := by
      have he : edgeMarkSlice S v = ∅ := by
        ext u
        exact ⟨fun hu => hv (hSB hu).2,False.elim⟩
      simp [w,he]
    have hF := edge_marked_void_subbox_fubini S hS U s V hSB a K hK
    have hW : edgeFubiniMarkWeight (volume.restrict (Icc 0 U)) a (edgeVoidWeight S) = w := by
      funext v
      exact edgeMarkSlice_prob_eq a U v ha S hS (fun p hp => (hSB hp).1)
    rw [hF,hW,←D.bounded_weighted s V w hw hwb hw0]
    have he (x : Ω) :
      μ (Prod.mk x ⁻¹' A) =
        ∏ i ∈ Finset.range (D.count s x), E ((edgeMarkSlice S (D.height s i x))ᶜ) := by
      have hh : Prod.mk x ⁻¹' A =
          ((Finset.range (D.count s x) : Finset ℕ) : Set ℕ).pi
            (fun i => (edgeMarkSlice S (D.height s i x))ᶜ) := by
        ext u
        simp only [Set.mem_preimage,A,Set.mem_setOf_eq,Set.disjoint_left,pts,
          edgeAiryMarksPoints,Set.mem_pi,Finset.mem_coe,Finset.mem_range,Set.mem_compl_iff,edgeMarkSlice]
        constructor
        · intro h i hi hS
          exact h ⟨i,hi,rfl⟩ hS
        · rintro h p ⟨i,hi,rfl⟩ hS
          exact h i hi hS
      rw [hh]
      exact edgeExpMarks_apply_coords a ha _ _ (fun i _ => (edgeMarkSlice_measurable S hS _).compl)
    have hf (x : Ω) : (μ (Prod.mk x ⁻¹' A)).toReal =
        ∏ i ∈ Finset.range (D.count s x), (1-E.real (edgeMarkSlice S (D.height s i x))) := by
      rw [he,ENNReal.toReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      change E.real (_ᶜ) = _
      rw [measureReal_compl (edgeMarkSlice_measurable S hS _),measureReal_univ_eq_one]
    change (((ν.prod μ).real A : ℝ):ℂ) = _
    unfold Measure.real
    rw [Measure.prod_apply hA,
      ←integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
        (Eventually.of_forall (fun x => measure_lt_top μ _)),←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hf]
    simp only [Complex.ofReal_prod,w,sub_eq_add_neg,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_neg]
  · exact edgeAiryMarksPoints_goodTop_measurable D s B hB
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.height_distinct s)] with z hz
    have hfin : (pts z).Finite := by
      have h : pts z = (fun i : ℕ => (z.2 i,D.height s i z.1)) '' (↑(Finset.range (D.count s z.1)) : Set ℕ) := by
        ext p
        simp [pts,edgeAiryMarksPoints,eq_comm]
      rw [h]
      exact (Finset.finite_toSet _).image _
    refine ⟨hfin.subset inter_subset_left,?_⟩
    rintro p ⟨⟨i,hi,rfl⟩,_⟩ r ⟨⟨j,hj,rfl⟩,_⟩ h
    rw [hz i hi j hj h]

#print axioms edgeAiryMarked_reference_box
end
end GinibreWall
