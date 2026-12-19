import MakSampledReach
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Choose increasing, possibly different scale at each generation, with
a simultaneous error guarantee under both laws. Each one-step application
may choose its new scale only after the previous scale has been fixed. -/
theorem choose_nested_cost_thresholds (μ : Measure Ω)
    (Bad : ℕ→ℕ→ℕ→ℕ→Set Ω) (Bad₀ : ℕ→ℕ→ℕ→Set Ω)
    (hstep : ∀ j a δ, 0<δ → ∃ b≥a, μ (Bad₀ j a b)≤δ ∧
      ∀ᶠ n in atTop,μ (Bad n j a b)≤δ)
    (cut r : ℕ) (δ : ℝ≥0∞) (hδ : 0<δ) :
    ∃ s : ℕ→ℕ, s 0=cut ∧ Monotone s ∧
      μ (⋃ j : {j // j<r},Bad₀ j.val (s j.val) (s (j.val+1)))≤δ ∧
      ∀ᶠ n in atTop,μ (⋃ j : {j // j<r},Bad n j.val (s j.val) (s (j.val+1)))≤δ := by
  classical
  let f : Fin r ≃ {j : ℕ // j<r} :=
    ⟨fun j => ⟨j.val,j.isLt⟩,fun j => ⟨j.val,j.property⟩,fun _ => rfl,fun _ => rfl⟩
  letI : Fintype {j : ℕ // j<r} := Fintype.ofEquiv (Fin r) f
  let d : ℝ≥0∞ := (r:ℝ≥0∞)+1
  have hd0 : d≠0 := by simp [d]
  have hdt : d≠∞ := by simp [d]
  let t := δ/d
  have ht : 0<t := ENNReal.div_pos hδ.ne' hdt
  choose b hb hb₀ hbn using (fun j a => hstep j a t ht)
  let s : ℕ→ℕ := Nat.rec cut (fun j a => b j a)
  have hh (j : ℕ) : s (j+1)=b j (s j) := rfl
  have hB (U : {j // j<r}→Set Ω) (hU : ∀ j, μ (U j)≤t) :
      μ (⋃ j,U j)≤δ := calc
    _ ≤ ∑' j, μ (U j) := measure_iUnion_le U
    _ ≤ ∑' _ : {j // j<r},t := ENNReal.tsum_le_tsum hU
    _ = (r:ℝ≥0∞)*t := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [show Fintype.card {j // j < r} = r from (Fintype.card_congr f.symm).trans (Fintype.card_fin r)]
    _ ≤ d*t := mul_le_mul' le_self_add le_rfl
    _ = δ := by rw [mul_comm,ENNReal.div_mul_cancel hd0 hdt]
  refine ⟨s,rfl,monotone_nat_of_le_succ (fun j => by rw [hh]; exact hb j (s j)),?_,?_⟩
  · exact hB _ (fun j => by rw [hh]; exact hb₀ j.val (s j.val))
  · have he : ∀ j : {j // j<r},∀ᶠ n in atTop,μ (Bad n j.val (s j.val) (s (j.val+1)))≤t := by
      intro j
      rw [hh]
      exact hbn _ _
    exact (eventually_all.mpr he).mono fun n hn => hB _ hn
end MakWindow
