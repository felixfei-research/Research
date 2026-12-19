import AABActualShadowExpectation
import Mathlib.Probability.Distributions.Uniform
open MeasureTheory ProbabilityTheory Set Function Finset Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid
abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)
abbrev Times (k : ℕ) := Fin k → ℝ
instance (k : ℕ) : MeasurableSpace (Perm k) := ⊤
instance (k : ℕ) : MeasurableSingletonClass (Perm k) := ⟨fun _ => MeasurableSet.of_discrete⟩

def clockLaw (k : ℕ) : Measure (Times k) := Measure.pi fun _ => unitUniform
instance (k : ℕ) : IsProbabilityMeasure (clockLaw k) := by unfold clockLaw; infer_instance

def rankLaw (k : ℕ) : Measure (Perm k) := (PMF.uniformOfFintype _).toMeasure

def rank {k : ℕ} (x : Times k) : Perm k := Tuple.sort (fun i => toLex (x i,i))
def sorted {k : ℕ} (x : Times k) : Times k := x ∘ rank x
def chamber {k : ℕ} (p : Perm k) : Set (Times k) := {x | StrictMono (x ∘ p)}

theorem rank_iff {k : ℕ} (x : Times k) (p : Perm k) :
    rank x = p ↔ StrictMono ((fun i => toLex (x i,i)) ∘ p) := by
  let key (i : Fin k) : ℝ ×ₗ Fin k := toLex (x i,i)
  have hk : Function.Injective key := fun i j h => congrArg (fun z => (ofLex z).2) h
  constructor
  · rintro rfl
    exact (Tuple.monotone_sort key).strictMono_of_injective (hk.comp (rank x).injective)
  · intro h
    apply Equiv.ext
    intro i
    have hh := Tuple.unique_monotone (Tuple.monotone_sort key) h.monotone
    exact hk (congrFun hh i)

theorem rank_eq_chamber {k : ℕ} {x : Times k} (hx : Injective x) (p : Perm k) :
    rank x = p ↔ x ∈ chamber p := by
  rw [rank_iff]
  constructor
  · intro hh i j hij
    have H := hh hij
    simp only [comp_apply, Prod.Lex.toLex_lt_toLex] at H
    exact H.elim id (fun h => False.elim (ne_of_lt hij (p.injective (hx h.1))))
  · intro hh i j hij
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hh hij))

theorem rank_measurable (k : ℕ) : Measurable (rank (k:=k)) := by
  apply measurable_to_countable' 
  intro p
  have he : rank (k:=k) ⁻¹' {p} = ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j),
      {x : Times k | x (p i) < x (p j) ∨ x (p i) = x (p j) ∧ p i < p j} := by
    ext x
    simp [rank_iff, StrictMono, Prod.Lex.toLex_lt_toLex]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_lt (measurable_pi_apply (p i)) (measurable_pi_apply (p j))).union
        ((measurableSet_eq_fun (measurable_pi_apply (p i)) (measurable_pi_apply (p j))).inter
          (show MeasurableSet {x : Times k | p i < p j} from MeasurableSet.const _))

theorem sorted_measurable (k : ℕ) : Measurable (sorted (k:=k)) := by
  apply measurable_pi_lambda
  intro i
  intro s hs
  have hh : (fun x : Times k => sorted x i) ⁻¹' s =
      ⋃ p : Perm k, (rank ⁻¹' {p}) ∩ ((fun x => x (p i)) ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨rank x, rfl,h⟩
    · rintro ⟨p,hp,h⟩
      simpa [sorted,hp] using h
  rw [hh]
  exact MeasurableSet.iUnion fun p => ((rank_measurable k) (measurableSet_singleton p)).inter
    ((measurable_pi_apply _) hs)

theorem chamber_measurable {k : ℕ} (p : Perm k) : MeasurableSet (chamber p) := by
  have he : chamber p = ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j),
      {x : Times k | x (p i) < x (p j)} := by ext x; simp [chamber,StrictMono]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

theorem clock_relabel {k : ℕ} (p : Perm k) :
    MeasurePreserving (fun x : Times k => x ∘ p) (clockLaw k) (clockLaw k) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin k => unitUniform) p.symm
  convert h using 1
  funext x i
  have hA := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin k => ℝ) p.symm x (p i)
  simpa only [Equiv.symm_apply_apply, Function.comp_def] using hA.symm

/-- Atomlessness plus pairwise independence, for the actual uniform clock product. -/
theorem clock_no_ties (k : ℕ) : ∀ᵐ x ∂clockLaw k, Injective x := by
  let v (i : Fin k) (x : Times k) := x i
  have hm (i : Fin k) : Measurable (v i) := measurable_pi_apply i
  have hh (i : Fin k) : (clockLaw k).map (v i) = unitUniform :=
    (measurePreserving_eval (fun _ : Fin k => unitUniform) i).map_eq
  have hi : iIndepFun v (clockLaw k) := by
    exact iIndepFun_pi (μ:=fun _ : Fin k => unitUniform)
      (fun _ => measurable_id.aemeasurable)
  have hpair (i j : Fin k) (hij : i ≠ j) : ∀ᵐ x ∂clockLaw k, v i x ≠ v j x := by
    have hp := (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable (hm j).aemeasurable).mp
      (hi.indepFun hij)
    rw [hh,hh] at hp
    have hs : MeasurableSet {z : ℝ×ℝ | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    apply (ae_map_iff ((hm i).prodMk (hm j)).aemeasurable hs).mp
    rw [hp]
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    exact ae_of_all _ fun x => by
      apply ae_iff.mpr
      simpa [Set.setOf_mem_eq] using (measure_singleton (μ:=unitUniform) x)
  have hall : ∀ᵐ x ∂clockLaw k, ∀ i j, i ≠ j → v i x ≠ v j x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i=j
    · exact ae_of_all _ (fun _ H => (H h).elim)
    · exact (hpair i j h).mono (fun _ h' _ => h')
  exact hall.mono fun x hx i j h => not_ne_iff.mp (fun h' => hx i j h' h)

def sortedLaw (k : ℕ) : Measure (Times k) := (clockLaw k).map sorted
instance (k : ℕ) : IsProbabilityMeasure (sortedLaw k) :=
  Measure.isProbabilityMeasure_map (sorted_measurable k).aemeasurable

theorem rank_sorted_section {k : ℕ} (p : Perm k) (A : Set (Times k)) (hA : MeasurableSet A) :
    clockLaw k ({x | rank x = p} ∩ sorted ⁻¹' A) =
      clockLaw k (chamber (1 : Perm k) ∩ A) := by
  let R (x : Times k) := x ∘ p
  have hI : ∀ᵐ x ∂clockLaw k, x ∈ ({y : Times k | rank y = p} ∩ sorted ⁻¹' A) ↔
      x ∈ R ⁻¹' (chamber (1 : Perm k) ∩ A) := by
    filter_upwards [clock_no_ties k] with x hx
    change (rank x = p ∧ sorted x ∈ A) ↔ (StrictMono (x ∘ p) ∧ R x ∈ A)
    constructor
    · rintro ⟨hr, hs⟩
      exact ⟨(rank_eq_chamber hx p).mp hr, by simpa [R,sorted,hr] using hs⟩
    · rintro ⟨hc, hs⟩
      have hr := (rank_eq_chamber hx p).mpr hc
      exact ⟨hr, by simpa [R,sorted,hr] using hs⟩
  rw [measure_congr (s := {x | rank x = p} ∩ sorted ⁻¹' A) (t := R ⁻¹' (chamber (1 : Perm k) ∩ A)) (hI.mono fun _ h => propext h), (clock_relabel p).measure_preimage ((chamber_measurable _).inter hA).nullMeasurableSet]

theorem sorted_mass {k : ℕ} (A : Set (Times k)) (hA : MeasurableSet A) :
    sortedLaw k A = (Fintype.card (Perm k) : ℝ≥0∞) * clockLaw k (chamber (1 : Perm k) ∩ A) := by
  let Q (p : Perm k) : Set (Times k) := {x | rank x = p} ∩ sorted ⁻¹' A
  have hu : sorted ⁻¹' A = ⋃ p, Q p := by
    ext x
    simp [Q]
  have hQ (p : Perm k) : MeasurableSet (Q p) :=
    ((rank_measurable k) (measurableSet_singleton p)).inter ((sorted_measurable k) hA)
  have hd : Pairwise (Disjoint on Q) := by
    intro p q hpq
    exact Set.disjoint_left.mpr fun x hx hy => hpq (hx.1.symm.trans hy.1)
  rw [sortedLaw, Measure.map_apply (sorted_measurable k) hA, hu, measure_iUnion hd hQ, tsum_fintype]
  simp only [Q, rank_sorted_section _ A hA, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem rank_sorted_joint (k : ℕ) :
    (clockLaw k).map (fun x => (rank x, sorted x)) = (rankLaw k).prod (sortedLaw k) := by
  haveI : IsProbabilityMeasure ((clockLaw k).map (fun x => (rank x, sorted x))) :=
    Measure.isProbabilityMeasure_map ((rank_measurable k).prodMk (sorted_measurable k)).aemeasurable
  apply Measure.ext_prod
  intro S A hS hA
  rw [Measure.map_apply ((rank_measurable k).prodMk (sorted_measurable k)) (hS.prod hA),
    Measure.prod_prod, rankLaw, PMF.toMeasure_uniformOfFintype_apply S hS, sorted_mass A hA]
  let Q (p : S) : Set (Times k) := {x | rank x = p.val} ∩ sorted ⁻¹' A
  have hu : (fun x : Times k => (rank x, sorted x)) ⁻¹' (S ×ˢ A) = ⋃ p, Q p := by
    ext x
    simp [Q]
  have hQ (p : S) : MeasurableSet (Q p) :=
    ((rank_measurable k) (measurableSet_singleton p.val)).inter ((sorted_measurable k) hA)
  have hd : Pairwise (Disjoint on Q) := by
    intro p q hpq
    exact Set.disjoint_left.mpr fun x hx hy => hpq (Subtype.ext (hx.1.symm.trans hy.1))
  rw [hu, measure_iUnion hd hQ, tsum_fintype]
  simp only [Q, rank_sorted_section _ A hA, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hNZ : (Fintype.card (Perm k) : ℝ≥0∞) ≠ 0 := by simp
  have hNT : (Fintype.card (Perm k) : ℝ≥0∞) ≠ ⊤ := by simp
  rw [← mul_assoc, ENNReal.div_mul_cancel hNZ hNT]
#print axioms rank_sorted_joint
end AABRank
