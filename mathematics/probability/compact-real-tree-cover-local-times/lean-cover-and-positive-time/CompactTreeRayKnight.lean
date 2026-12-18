import CompactTreeSkeleton
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace CompactTreeLocalTimes

theorem ray_knight_uniform_growth {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [SecondCountableTopology X] [Nonempty X]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℕ→Ω→X→ℝ)
    (G G' : Ω→X→ℝ)
    (hL : ∀ n x,Measurable (fun ω=>L n ω x))
    (hGc : ∀ x,Measurable (fun ω=>G ω x))
    (hGc' : ∀ x,Measurable (fun ω=>G' ω x))
    (continuousL : ∀ᵐ ω ∂P,∀ n,Continuous (L n ω))
    (tail tail' : ℕ→ℝ≥0∞) (hTail : (∑' n,(tail n + tail' n)) < ⊤)
    (tails : ∀ n : ℕ, P {ω | ∃ x, Real.sqrt n/4 < |G ω x|} ≤ tail n)
    (tails' : ∀ n : ℕ, P {ω | ∃ x, Real.sqrt n/4 < |G' ω x|} ≤ tail' n)
    (law : ∀ n (d : ℕ→X), Measure.map (fun ω j=> L n ω (d j)+(G' ω (d j))^2/2) P =
      Measure.map (fun ω j=> ((G ω (d j))+Real.sqrt (2*(n:ℝ)))^2/2) P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,∀ x,(n:ℝ)/8≤L n ω x := by
  let d : ℕ→X := TopologicalSpace.denseSeq X
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  let B (n : ℕ) : Set (ℕ→ℝ) := ⋃ j : ℕ, { f | f j<(n:ℝ)/4}
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun j=>measurableSet_lt (measurable_pi_apply j) measurable_const
  let K (n : ℕ) : Ω→ℕ→ℝ := fun ω j=>L n ω (d j)+(G' ω (d j))^2/2
  let H (n : ℕ) : Ω→ℕ→ℝ := fun ω j=>((G ω (d j))+Real.sqrt (2*(n:ℝ)))^2/2
  have hKm (n : ℕ) : Measurable (K n) :=
    measurable_pi_lambda _ fun j=>(hL n (d j)).add (((hGc' (d j)).pow_const 2).div_const 2)
  have hHm (n : ℕ) : Measurable (H n) :=
    measurable_pi_lambda _ fun j=>(((hGc (d j)).add_const _).pow_const 2).div_const 2
  have hBH (n : ℕ) : H n ⁻¹' B n ⊆ {ω : Ω | ∃ x : X,Real.sqrt n/4 < |G ω x|} := by
    intro ω hω
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show H n ω∈B n from hω)
    refine ⟨d j,?_⟩
    by_contra! h
    have hn : 0≤(n:ℝ) := by positivity
    have hs : Real.sqrt n≤Real.sqrt (2*(n:ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have hg := (abs_le.mp h).1
    have hr : (3/4:ℝ)*Real.sqrt n≤G ω (d j)+Real.sqrt (2*(n:ℝ)) := by linarith
    have hf : (n:ℝ)/4≤H n ω j := by
      have ht := pow_le_pow_left₀ (show 0≤(3/4:ℝ)*Real.sqrt n by positivity) hr 2
      dsimp [H]
      rw [mul_pow,Real.sq_sqrt hn] at ht
      nlinarith
    exact (not_lt_of_ge hf) hj
  let F (n : ℕ) : Set Ω := K n ⁻¹' B n ∪ {ω | ∃ x,Real.sqrt n/4 < |G' ω x|}
  have hF (n : ℕ) : P (F n)≤tail n+tail' n := by
    have hEq : P (K n ⁻¹' B n)=P (H n ⁻¹' B n) := by
      rw [←Measure.map_apply (hKm n) (hBm n),←Measure.map_apply (hHm n) (hBm n)]
      rw [law n d]
    apply (measure_union_le _ _).trans
    apply add_le_add _ (tails' n)
    rw [hEq]
    exact (measure_mono (hBH n)).trans (tails n)
  have hsum : (∑' n,P (F n))≠⊤ := ((ENNReal.tsum_le_tsum hF).trans_lt hTail).ne
  filter_upwards [ae_eventually_notMem hsum,continuousL] with ω hω hC
  filter_upwards [hω] with n hn
  have hdense (j : ℕ) : (n:ℝ)/8≤L n ω (d j) := by
    have hk : (n:ℝ)/4≤K n ω j := by
      by_contra! hh
      exact hn (Or.inl (mem_iUnion.mpr ⟨j,hh⟩))
    have hg : |G' ω (d j)|≤Real.sqrt n/4 := by
      by_contra! h
      exact hn (Or.inr ⟨d j,h⟩)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [sq_abs,div_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ))] at hh
    dsimp [K] at hk
    norm_num at hh
    have hn0 : (0:ℝ)≤n := by positivity
    linarith
  intro x
  exact (isClosed_le continuous_const (hC n)).closure_subset_iff.2
    (fun y hy=>by obtain ⟨j,rfl⟩ := hy; exact hdense j) (hd x)

#print axioms ray_knight_uniform_growth
end CompactTreeLocalTimes
