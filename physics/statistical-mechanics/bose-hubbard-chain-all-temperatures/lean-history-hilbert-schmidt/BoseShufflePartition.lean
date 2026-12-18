import BoseShuffleMeasure
import BoseBondMeasurePair

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000

def chamberOnSector (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1))) :
    Set (Times s.1 × Times t.1) :=
      mergeTimeEquiv s.1 t.1 ⁻¹' shuffleChamber p 1

theorem chamberOnSector_measurable (s t : MarkShape) (p : Equiv.Perm (Fin (s.1+t.1))) :
    MeasurableSet (chamberOnSector s t p) :=
  (measurable_shuffleChamber p 1).preimage (mergeTimeEquiv s.1 t.1).measurable

theorem sector_chamber_chronology (s t : MarkShape) (x : Times s.1 × Times t.1)
    (p : Equiv.Perm (Fin (s.1+t.1))) (hx : x ∈ chamberOnSector s t p) :
    Function.Injective (joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩) ∧
      p = Tuple.sort (joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩) := by
  let z := mergeTimeEquiv s.1 t.1 x
  have hz : joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩ = z := join_eq_merge _ _
  have hp : z ∈ shuffleChamber p 1 := hx
  have hi : Function.Injective z := fun i j h => by
    have E : (z ∘ p) (p.symm i) = (z ∘ p) (p.symm j) := by simpa using h
    exact p.symm.injective (hp.1.injective E)
  have e : z ∘ p = z ∘ Tuple.sort z :=
    Tuple.unique_monotone hp.1.monotone (Tuple.monotone_sort z)
  rw [hz]
  exact ⟨hi,Equiv.ext fun i => hi (congrFun e i)⟩

theorem chamberOnSector_pairwise (s t : MarkShape) :
    Pairwise (fun p q : Equiv.Perm (Fin (s.1+t.1)) => Disjoint (chamberOnSector s t p) (chamberOnSector s t q)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hpq ((sector_chamber_chronology s t x p hx).2.trans
    (sector_chamber_chronology s t x q hy).2.symm)

theorem sector_integral_chambers (Q R : ℕ) (β U μ J : ℝ) (s t : MarkShape)
    (hβJ : 0 ≤ β*J) :
    (∫⁻ x, ENNReal.ofReal (bondKernel Q β U μ J (historyPair s t x).1 (historyPair s t x).2 *
      bondKernel R β U μ J (historyPair s t x).1 (historyPair s t x).2)
      ∂((sectorMeasure s).prod (sectorMeasure t))) =
    ∑' p : Equiv.Perm (Fin (s.1+t.1)),
      ∫⁻ x in chamberOnSector s t p,
        ENNReal.ofReal ((pairWord Q R β U μ J 0 (joinEventsOn
          (historyPair s t x).1 (historyPair s t x).2 p)).trace)
        ∂((sectorMeasure s).prod (sectorMeasure t)) := by
  let f (x : Times s.1 × Times t.1) :=
    ENNReal.ofReal (bondKernel Q β U μ J (historyPair s t x).1 (historyPair s t x).2 *
      bondKernel R β U μ J (historyPair s t x).1 (historyPair s t x).2)
  let ch := chamberOnSector s t
  let ν := (sectorMeasure s).prod (sectorMeasure t)
  change (∫⁻ x, f x ∂ν) = _
  have hu : ∀ᵐ x ∂ν, x ∈ ⋃ p, ch p := by
    dsimp [ν,sectorMeasure]
    rw [Measure.prod_restrict]
    have hinj := ae_join_injective s t
    filter_upwards [ae_restrict_mem ((simplex_measurable _ _).prod (simplex_measurable _ _)),
      ae_restrict_of_ae hinj] with x hx hi
    rw [join_eq_merge] at hi
    apply Set.mem_iUnion.mpr
    let z := mergeTimeEquiv s.1 t.1 x
    have H (i : Fin (s.1+t.1)) : z i ∈ Ioo (0:ℝ) 1 := by
      change mergeTimeEquiv s.1 t.1 (x.1,x.2) i ∈ _
      rw [← join_eq_merge (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory)]
      unfold joinTimes
      rcases h : finSumFinEquiv.symm i with k | l
      · simpa only [Function.comp_apply,h,Sum.elim_inl] using hx.1.2 k
      · simpa only [Function.comp_apply,h,Sum.elim_inr] using hx.2.2 l
    exact (distinct_chronology hi H).exists
  calc
    (∫⁻ x, f x ∂ν) = ∫⁻ x in ⋃ p, ch p, f x ∂ν := by rw [Measure.restrict_eq_self_of_ae_mem hu]
    _ = _ := ?_
  rw [lintegral_iUnion (chamberOnSector_measurable s t)
    (chamberOnSector_pairwise s t)]
  apply tsum_congr
  intro p
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (chamberOnSector_measurable s t p)] with x hx
  obtain ⟨hi,e⟩ := sector_chamber_chronology s t x p hx
  simp only [f,bondKernel,historyPair,hi,if_true,e]
  rw [exact_mixed_trace_double Q R β U μ J hβJ]

end BoseTransfer
