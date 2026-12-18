import BoseSimplex
import Mathlib.Data.Fin.Tuple.Sort

open Set MeasureTheory
noncomputable section
namespace BoseTransfer

def shuffleChamber {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℝ) : Set (Times n) :=
  (fun x => x ∘ p) ⁻¹' timeSimplex n T

theorem measurable_shuffleChamber {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℝ) :
    MeasurableSet (shuffleChamber p T) :=
  (simplex_measurable _ _).preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (p i))

theorem distinct_chronology {n : ℕ} {x : Times n} {T : ℝ}
    (hx : Function.Injective x) (ht : ∀ i, x i ∈ Ioo 0 T) :
    ∃! p : Equiv.Perm (Fin n), x ∈ shuffleChamber p T := by
  let p := Tuple.sort x
  have hp : x ∈ shuffleChamber p T := by
    refine ⟨(Tuple.monotone_sort x).strictMono_of_injective (hx.comp p.injective),fun i => ht (p i)⟩
  refine ⟨p,hp,fun q hq => ?_⟩
  have e : x ∘ q = x ∘ p := Tuple.unique_monotone hq.1.monotone hp.1.monotone
  exact Equiv.ext fun i => hx (congrFun e i)

theorem time_chamber_partition_pointwise {n : ℕ} {T : ℝ} {x : Times n} :
    x ∈ ⋃ p : Equiv.Perm (Fin n), shuffleChamber p T ↔
    Function.Injective x ∧ ∀ i, x i ∈ Ioo 0 T := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    refine ⟨?_, fun i => by simpa using hp.2 (p.symm i)⟩
    intro i j hij
    have e := hp.1.injective (a₁ := p.symm i) (a₂ := p.symm j) (by simpa using hij)
    exact p.symm.injective e
  · rintro ⟨hx,ht⟩
    exact Set.mem_iUnion.mpr (distinct_chronology hx ht).exists

end BoseTransfer
