import FamilyNormalize
import SylvesterQuantCount

noncomputable section
namespace SylvesterFamily
open Set MeasureTheory
open scoped ENNReal BigOperators

def rawBox (j : Sylvester.Index) : Set Sample :=
  Set.univ.pi (fun i => Sylvester.C (Sylvester.label j i))

def rawLaw (e : ℝ) : Measure Sample :=
  Measure.pi fun _ : Fin 3 => (ENNReal.ofReal (mass e))⁻¹ • planar.restrict (P e)

def normalizedLaw (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) : Measure Sample :=
  Measure.pi fun _ : Fin 3 => planar.restrict (K e he he')

theorem floorSegment_segment {e : ℝ} (he : 0<e) :
    floorSegment e = segment ℝ (0,0) (e,0) := by
  ext z
  constructor
  · rintro ⟨⟨hx,hxe⟩,hy⟩
    let t := z.1/e
    have ht : 0≤t := div_nonneg hx he.le
    have ht' : t≤1 := (div_le_one he).mpr hxe
    refine ⟨1-t,t,sub_nonneg.mpr ht',ht,by ring,?_⟩
    change z.2=0 at hy
    apply Prod.ext
    · change (1-t)*0+t*e=z.1
      dsimp only [t]
      field_simp
      ring
    · simpa using hy.symm
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    change (0≤a*0+b*e ∧ a*0+b*e≤e) ∧ a*0+b*0=0
    simp only [mul_zero,zero_add,add_zero,and_true]
    exact ⟨mul_nonneg hb he.le,by nlinarith [mul_nonneg ha he.le]⟩

theorem hull_floor_raw {e : ℝ} (he : 0<e) (S : Set Pt) :
    convexHull ℝ (floorSegment e ∪ S) = convexHull ℝ ({(0,0),(e,0)} ∪ S) := by
  rw [floorSegment_segment he, ← convexHull_pair]
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro z (hz|hz)
    · exact convexHull_mono (show ({(0,0),(e,0)} : Set Pt) ⊆ {(0,0),(e,0)} ∪ S from fun _ h => Or.inl h) hz
    · exact subset_convexHull _ _ (Or.inr hz)
  · apply convexHull_mono
    exact union_subset_union (subset_convexHull _ _) (Subset.rfl)

theorem event_floor_shrink {e f : ℝ} (hef : e≤f) {z : Sample}
    (hz : z∈rawEvent f) : z∈rawEvent e := by
  unfold rawEvent at hz ⊢
  intro i
  have hm : convexHull ℝ (floorSegment e ∪ range z) ⊆ convexHull ℝ (floorSegment f ∪ range z) :=
    convexHull_mono (union_subset_union (fun _ h => ⟨⟨h.1.1,h.1.2.trans hef⟩,h.2⟩) Subset.rfl)
  exact ⟨subset_closure (subset_convexHull _ _ (Or.inr ⟨i,rfl⟩)),
    fun h => (hz i).2 (interior_mono hm h)⟩

theorem raw_event_perm (e : ℝ) (z : Sample) (p : Equiv.Perm (Fin 3)) :
    z ∘ p ∈ rawEvent e → z ∈ rawEvent e := by
  intro h i
  have hr : Set.range (z ∘ p) = Set.range z := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p.symm i,by simp⟩
  have hh := h (p.symm i)
  simp only [Function.comp_apply,Equiv.apply_symm_apply,hr] at hh
  exact hh

set_option maxRecDepth 3000 in
theorem rawBox_subset_fixed (j : Sylvester.Index) : rawBox j ⊆ rawEvent Sylvester.e := by
  classical
  intro z hz
  apply raw_event_perm _ z j.2.symm
  let z' := z ∘ j.2.symm
  have hC (i : Fin 3) : z' i ∈ Sylvester.C (Sylvester.tuple j.1.val i) := by
    have hh := hz (j.2.symm i) (mem_univ _)
    simpa [Sylvester.label,z'] using hh
  have hg := (Finset.mem_filter.mp j.1.property).2.2
  simp only [SylvesterGrid.good,Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨hij,hik⟩,hjk⟩,htr⟩
  have hor0 : 0 < Sylvester.orient (0,0) (Sylvester.e,0) (z' 0) := by
    have ha2 := (hC 0).2.1
    have he : Sylvester.e ≤ Sylvester.lowY (Sylvester.tuple j.1.val 0) := by
      unfold Sylvester.lowY
      exact le_add_of_nonneg_right (by positivity)
    simpa [Sylvester.orient] using mul_pos Sylvester.epos (Sylvester.epos.trans_le (he.trans ha2))
  have h₁ := Sylvester.pair_real hij (hC 0) (hC 1)
  have h₂ := Sylvester.pair_real hik (hC 0) (hC 2)
  have h₃ := Sylvester.pair_real hjk (hC 1) (hC 2)
  have ht := Sylvester.triple_real htr (hC 0) (hC 1) (hC 2)
  have hh := Sylvester.ordered_frontiers (0,0) (Sylvester.e,0) (z' 0) (z' 1) (z' 2)
    hor0 h₁.1 h₃.1 h₁.2 h₃.2 h₂.2 ht
  have hs : ({(0,0),(Sylvester.e,0)} ∪ Set.range z') =
    ({(0,0),(Sylvester.e,0),z' 0,z' 1,z' 2}:Set Pt) := by
    ext x
    simp only [mem_union,mem_insert_iff,mem_singleton_iff,mem_range]
    constructor
    · rintro ((rfl|rfl)|⟨i,rfl⟩) <;> try tauto
      fin_cases i <;> tauto
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨0,rfl⟩
      · exact Or.inr ⟨1,rfl⟩
      · exact Or.inr ⟨2,rfl⟩
  intro i
  rw [hull_floor_raw Sylvester.epos,hs]
  fin_cases i
  exacts [hh.1,hh.2.1,hh.2.2]

theorem cell_common (i : SylvesterGrid.Tile) :
    Sylvester.C i ⊆ Icc (0:ℝ) 1 ×ˢ Icc (1/100:ℝ) 1 := by
  intro z hz
  have h₀ := Sylvester.cell_in_P i hz
  have hy : (1/100:ℝ)≤Sylvester.lowY i := by unfold Sylvester.lowY Sylvester.e; apply le_add_of_nonneg_right; positivity
  exact ⟨⟨h₀.1,h₀.2.1⟩,⟨hy.trans hz.2.1,h₀.2.2.2.1⟩⟩

theorem rawBoxes_disjoint : Pairwise (fun a b : Sylvester.Index => Disjoint (rawBox a) (rawBox b)) := by
  intro a b hab
  have h : Sylvester.label a ≠ Sylvester.label b := fun h => hab (Sylvester.label_inj h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Set.disjoint_left.mpr fun z ha hb =>
    Set.disjoint_left.mp (Sylvester.cell_disjoint hi) (ha i (mem_univ _)) (hb i (mem_univ _))

theorem rawBox_measurable (j : Sylvester.Index) : MeasurableSet (rawBox j) :=
  MeasurableSet.univ_pi fun i => measurableSet_Ico.prod measurableSet_Ico

theorem rawMarginal_prob (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    IsProbabilityMeasure ((ENNReal.ofReal (mass e))⁻¹ • planar.restrict (P e)) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,← mass_ofReal e he he']
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (mass_pos e he he'))) ENNReal.ofReal_ne_top

theorem rawBox_weight (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) (j : Sylvester.Index) :
    ENNReal.ofReal ((99/12100:ℝ)^3) ≤ rawLaw e (rawBox j) := by
  letI := rawMarginal_prob e he he'
  rw [rawLaw,rawBox,Measure.pi_pi]
  have h₀ : 1≤(ENNReal.ofReal (mass e))⁻¹ := by
    apply (ENNReal.one_le_inv).2
    rw [mass_ofReal e he he']
    exact (mass_bounds e he he').2
  have h (i : Fin 3) : ENNReal.ofReal (99/12100:ℝ) ≤
      ((ENNReal.ofReal (mass e))⁻¹ • planar.restrict (P e)) (Sylvester.C (Sylvester.label j i)) := by
    have HC : MeasurableSet (Sylvester.C (Sylvester.label j i)) := measurableSet_Ico.prod measurableSet_Ico
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply HC,
      Set.inter_eq_left.mpr ((cell_common _).trans (common_rectangle e he he')),Sylvester.raw_mass]
    simpa using mul_le_mul_right' h₀ (ENNReal.ofReal (99/12100:ℝ))
  have hi := Finset.prod_le_prod' (fun i (_ : i∈Finset.univ) => h i)
  simpa [← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤99/12100)] using hi

theorem uniform_raw_bound (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    ENNReal.ofReal (69413193/332750000:ℝ) ≤ rawLaw e (rawEvent e) := by
  classical
  have he'R : e≤Sylvester.e := he'
  have hs : (⋃ j : Sylvester.Index, rawBox j) ⊆ rawEvent e := iUnion_subset fun j _ h =>
    event_floor_shrink he'R (rawBox_subset_fixed j h)
  have HE := measure_mono (μ:=rawLaw e) hs
  rw [measure_iUnion rawBoxes_disjoint rawBox_measurable,tsum_fintype] at HE
  have hm := (Finset.sum_le_sum fun (j : Sylvester.Index) (_ : j∈Finset.univ) => rawBox_weight e he he' j).trans HE
  have hcount := Sylvester.distinct_quant_cells
  have hcard : 380868 ≤ Fintype.card Sylvester.Index := by
    simp only [Sylvester.Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin]
    norm_num [Nat.factorial] at *
    omega
  have EQ : ENNReal.ofReal (69413193/332750000:ℝ) =
      (380868:ℝ≥0∞)*ENNReal.ofReal ((99/12100:ℝ)^3) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  rw [EQ]
  refine (mul_le_mul_right' (by exact_mod_cast hcard : (380868:ℝ≥0∞) ≤ Fintype.card Sylvester.Index) _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hm

#print axioms uniform_raw_bound
end SylvesterFamily
