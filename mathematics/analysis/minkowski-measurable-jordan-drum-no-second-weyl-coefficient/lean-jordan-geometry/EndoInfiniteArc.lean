import EndoArcJoin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped Topology
variable {X : Type*} [MetricSpace X]

def timeCell (n : ℕ) : Set ℝ := Icc n (n+1)
def gluedRay (f : ℕ→ℝ→X) (t : ℝ) : X := f ⌊t⌋₊ t

theorem timeCell_cover : ⋃ n, timeCell n = Ici 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (Nat.cast_nonneg n).trans hn.1
  · intro hx
    exact mem_iUnion.mpr ⟨⌊x⌋₊,Nat.floor_le hx,(Nat.lt_floor_add_one x).le⟩

theorem timeCell_locallyFinite : LocallyFinite timeCell := by
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt (x+1)
  refine ⟨Iio (x+1),isOpen_Iio.mem_nhds (show x∈Iio (x+1) from (lt_add_of_pos_right x zero_lt_one)),?_⟩
  exact (Finset.range N).finite_toSet.subset (by
    intro n hn
    obtain ⟨u,hu,hu'⟩ := hn
    have hn' : (n:ℝ)<N := hu.1.trans_lt (hu'.trans hN)
    exact Finset.mem_range.mpr (by exact_mod_cast hn'))

theorem gluedRay_eq (f : ℕ→ℝ→X) (endpoints : ∀ n, f n (n+1)=f (n+1) (n+1)) (n : ℕ) :
    EqOn (gluedRay f) (f n) (timeCell n) := by
  intro t ht
  have ht0 : 0≤t := (Nat.cast_nonneg n).trans ht.1
  by_cases h : t<(n:ℝ)+1
  · unfold gluedRay
    rw [(Nat.floor_eq_iff ht0).mpr ⟨ht.1,h⟩]
  · have e : t=(n:ℝ)+1 := le_antisymm ht.2 (le_of_not_gt h)
    unfold gluedRay
    rw [e,show (n:ℝ)+1=((n+1:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]
    simpa using (endpoints n).symm

theorem gluedRay_continuous (f : ℕ→ℝ→X) (endpoints : ∀ n, f n (n+1)=f (n+1) (n+1))
    (hc : ∀ n, ContinuousOn (f n) (timeCell n)) :
    ContinuousOn (gluedRay f) (Ici 0) := by
  rw [← timeCell_cover]
  exact timeCell_locallyFinite.continuousOn_iUnion (fun _ => isClosed_Icc)
    (fun n => (hc n).congr (gluedRay_eq f endpoints n))

theorem gluedRay_injective (f : ℕ→ℝ→X)
    (sep : ∀ n m t s, t∈timeCell n → s∈timeCell m → f n t=f m s → t=s) :
    InjOn (gluedRay f) (Ici 0) := by
  intro t ht s hs e
  exact sep _ _ _ _ ⟨Nat.floor_le ht,(Nat.lt_floor_add_one _).le⟩
    ⟨Nat.floor_le hs,(Nat.lt_floor_add_one _).le⟩ e

theorem gluedRay_tendsto (f : ℕ→ℝ→X) (p : X)
    (ht : ∀ r>0, ∀ᶠ n in atTop, ∀ s∈timeCell n, dist (f n s) p < r) :
    Tendsto (gluedRay f) atTop (𝓝 p) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht r hr)
  filter_upwards [eventually_ge_atTop (N:ℝ)] with t ht'
  have hT : N≤⌊t⌋₊ := Nat.le_floor ht'
  have hh : t∈timeCell ⌊t⌋₊ := ⟨Nat.floor_le ((Nat.cast_nonneg N).trans ht'),(Nat.lt_floor_add_one _).le⟩
  exact hN _ hT t hh

#print axioms gluedRay_continuous
#print axioms gluedRay_tendsto
end EndoJordan
