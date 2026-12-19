import MakJointTests
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]

theorem measure_together (μ : Measure Ω) (f : ℕ → Ω → X) (g : Ω → X)
    (A : ℕ → ℕ → Ω → X) (B : ℕ → Ω → X)
    (hLocal : ∀ m, TendstoInMeasure μ (A m) atTop (B m))
    (hErr : ∀ ε > (0:ℝ), ∀ δ > (0:ENNReal), ∃ m,
       μ {ω | ε ≤ dist (B m ω) (g ω)} ≤ δ ∧
       ∀ᶠ n in atTop, μ {ω | ε ≤ dist (f n ω) (A m n ω)} ≤ δ) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mpr
  intro δ hδ
  have hd : 0 < δ / 2 / 2 := by
    exact ENNReal.div_pos (ENNReal.div_pos hδ.ne' (by norm_num)).ne' (by norm_num)
  obtain ⟨m,hm,hn⟩ := hErr (ε/3) (by positivity) _ hd
  have hl := (tendstoInMeasure_iff_dist.mp (hLocal m)) (ε/3) (by positivity)
  have hm2 := (ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mp hl) _ hd
  filter_upwards [hn,hm2] with n h₁ h₂
  change μ {ω | ε ≤ dist (f n ω) (g ω)} ≤ δ
  change μ {ω | ε/3 ≤ dist (A m n ω) (B m ω)} ≤ δ/2/2 at h₂
  let S := {ω | ε/3 ≤ dist (f n ω) (A m n ω)}
  let T := {ω | ε/3 ≤ dist (A m n ω) (B m ω)}
  let U := {ω | ε/3 ≤ dist (B m ω) (g ω)}
  have hSTU : {ω | ε ≤ dist (f n ω) (g ω)} ⊆ (S ∪ T) ∪ U := by
    intro ω hω
    by_contra hnω
    simp only [mem_union, not_or,S,T,U,mem_setOf_eq,not_le] at hnω
    have htri1 := dist_triangle (f n ω) (A m n ω) (g ω)
    have htri2 := dist_triangle (A m n ω) (B m ω) (g ω)
    change ε ≤ dist (f n ω) (g ω) at hω
    linarith [hnω.1.1,hnω.1.2,hnω.2]
  calc
    _ ≤ μ ((S ∪ T) ∪ U) := measure_mono hSTU
    _ ≤ (μ S + μ T) + μ U := (measure_union_le _ _).trans
      (add_le_add_right (measure_union_le _ _) _)
    _ ≤ (δ/2/2 + δ/2/2) + δ/2/2 := add_le_add (add_le_add h₁ h₂) hm
    _ ≤ δ := by
      rw [ENNReal.add_halves]
      exact (add_le_add_left ((le_add_self : δ/2/2 ≤ δ/2/2 + δ/2/2).trans_eq (ENNReal.add_halves (δ/2))) _).trans_eq
        (ENNReal.add_halves δ)
end MakWindow
