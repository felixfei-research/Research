import BrownianSpanUpper
import BrownianSpanSignBlock
import Mathlib.Probability.Independence.Basic
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace BrownianSpan
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def halfBlock (n : ℕ) : ℝ := (2*((n:ℝ)+1))⁻¹

noncomputable def blockEvent (W : Ω→ℝ→ℝ) (sgn : ℝ) (n i : ℕ) : Set Ω :=
  {x | SignBlock sgn (2*i*halfBlock n) (halfBlock n) (W x)}

theorem eventually_sign_block (ν : Measure Ω) [IsProbabilityMeasure ν] (W : Ω→ℝ→ℝ) (sgn : ℝ)
    (hm : ∀ n i, MeasurableSet (blockEvent W sgn n i))
    (hi : ∀ n, iIndepSet (fun i : Fin n => blockEvent W sgn n i) ν)
    (hp : ∀ n i, i<n → ν (blockEvent W sgn n i) = (1:ℝ≥0∞)/4) :
    ∀ᵐ x ∂ν, ∀ᶠ n in atTop, ∃ i<n, x∈blockEvent W sgn n i := by
  classical
  let A (n : ℕ) := ⋂ i : Fin n, (blockEvent W sgn n i)ᶜ
  have hconv (a : ℕ) : ENNReal.ofReal ((a:ℝ)/4) = (a:ℝ≥0∞)/4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast]
    norm_num
  have hsub : (1:ℝ≥0∞) - 1/4 = 3/4 := by
    have hconv1 := hconv 1
    have hconv3 := hconv 3
    push_cast at hconv1 hconv3
    rw [← hconv1,← hconv3,← ENNReal.ofReal_one,← ENNReal.ofReal_sub (p := (1:ℝ)) (q := (1:ℝ)/4) (by norm_num)]
    congr 1
    ring
  have hA (n) : ν (A n) = ((3:ℝ≥0∞)/4)^n := by
    have h := (iIndepSet_iff _ _).1 (hi n) (univ : Finset (Fin n))
      (f := fun i => (blockEvent W sgn n i)ᶜ) fun i _ =>
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
    have hk (i : Fin n) : ν ((blockEvent W sgn n i)ᶜ) = (3:ℝ≥0∞)/4 := by
      rw [measure_compl (hm n i) (measure_ne_top _ _),hp n i i.isLt,measure_univ,hsub]
    simpa [A,hk] using h
  have heq (n : ℕ) : ((3:ℝ≥0∞)/4)^n = ENNReal.ofReal (((3:ℝ)/4)^n) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    exact (hconv 3).symm
  have hgeo : Summable (fun n : ℕ => ((3:ℝ)/4)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfin : ∑' n, ν (A n) ≠ ⊤ := by
    simp_rw [hA,heq]
    exact hgeo.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with x hx
  filter_upwards [hx] with n hn
  have hf : ∃ i : Fin n, x ∈ blockEvent W sgn n i := by
    simpa [A] using hn
  exact ⟨hf.choose,hf.choose.isLt,hf.choose_spec⟩

theorem block_geometry {i n : ℕ} (hi : i<n) :
    0≤2*i*halfBlock n ∧ 2*i*halfBlock n + 2*halfBlock n ≤ 1 := by
  have hn : 0 < 2*((n:ℝ)+1) := by positivity
  have hc : (i:ℝ)≤(n:ℝ) := by exact_mod_cast hi.le
  refine ⟨by unfold halfBlock; positivity,?_⟩
  unfold halfBlock
  rw [← add_mul,← div_eq_mul_inv,div_le_one₀ hn]
  linarith

theorem ae_frontier_away_zero (ν : Measure Ω) [IsProbabilityMeasure ν]
    (W : Ω→ℝ→ℝ) (hW : ∀ x, ContinuousOn (W x) timeUnit)
    (hm : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, MeasurableSet (blockEvent W sgn n i))
    (hi : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n, iIndepSet (fun i : Fin n => blockEvent W sgn n i) ν)
    (hp : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, i<n → ν (blockEvent W sgn n i) = (1:ℝ≥0∞)/4) :
    ∀ᵐ x ∂ν, ∃ a : ℝ, 0<a ∧ ∀ h∈frontier (spanSet (W x)), a≤(h:ℝ) := by
  have h1 : (1:ℝ)∈({1,-1}:Set ℝ) := by simp
  have h2 : (-1:ℝ)∈({1,-1}:Set ℝ) := by simp
  filter_upwards [eventually_sign_block ν W 1 (hm _ h1) (hi _ h1) (hp _ h1),
    eventually_sign_block ν W (-1) (hm _ h2) (hi _ h2) (hp _ h2)] with x hx hy
  have h := hx.and hy
  obtain ⟨n,hn1,hn2⟩ := h.exists
  obtain ⟨i,hin,hiS⟩ := hn1
  obtain ⟨j,hjn,hjS⟩ := hn2
  obtain ⟨hi0,hi1⟩ := block_geometry hin
  obtain ⟨hj0,hj1⟩ := block_geometry hjn
  refine ⟨halfBlock n,by unfold halfBlock; positivity,?_⟩
  exact fun h hh => small_lags_frontier_excluded
    (opposite_blocks_small_lags (hW _) hi0 hj0 hi1 hj1 hiS hjS) hh
end BrownianSpan
