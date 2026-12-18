import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SpanRanking

def increasingMajorant (a : ℕ→ℕ) : ℕ→ℕ
  | 0 => a 0
  | n+1 => max (increasingMajorant a n+1) (a (n+1))

theorem all_subseq_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Y : ℕ→ℕ→Ω→ℝ} {Z : ℕ→Ω→ℝ}
    (h : ∀ k,TendstoInMeasure μ (Y k) atTop (Z k)) :
    ∃ s : ℕ→ℕ, StrictMono s ∧
      ∀ᵐ ω ∂μ,∀ k,Tendsto (fun n=>Y k (s n) ω) atTop (𝓝 (Z k ω)) := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  let P := fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have hP (n : ℕ) : 0<P n := by dsimp [P]; positivity
  have hAll (n : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ k∈Finset.range (n+1),
      μ {ω | ε n≤dist (Y k j ω) (Z k ω)}<P n := by
    rw [eventually_all_finset]
    intro k _
    exact (tendstoInMeasure_iff_dist.mp (h k) (ε n) (hε n)).eventually_lt_const (hP n)
  have hh : ∀ n,∃ j : ℕ,∀ m≥j,∀ k∈Finset.range (n+1),
      μ {ω | ε n≤dist (Y k m ω) (Z k ω)}<P n :=
    fun n=>eventually_atTop.mp (hAll n)
  choose a ha using hh
  let s := increasingMajorant a
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun n=>lt_of_lt_of_le
    (Nat.lt_succ_self _) (show s n+1≤s (n+1) from le_max_left _ _))
  have hsA (n) : a n≤s n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨s,hs,?_⟩
  rw [ae_all_iff]
  intro k
  let E := fun n : ℕ => if k≤n then {ω | ε n≤dist (Y k (s n) ω) (Z k ω)} else ∅
  have hM (n : ℕ) : μ (E n)≤P n := by
    by_cases hk : k≤n
    · simpa only [E,if_pos hk] using (ha n (s n) (hsA n) k (Finset.mem_range.mpr (by omega))).le
    · simp [E,hk]
  have hSum : (∑' n,μ (E n))≠⊤ := by
    apply ne_top_of_le_ne_top (b:=∑' n,P n)
    · exact (summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)).tsum_ofReal_ne_top
    · exact ENNReal.tsum_le_tsum hM
  filter_upwards [ae_eventually_notMem hSum] with ω hω
  rw [Metric.tendsto_nhds]
  intro e he
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,one_div] using (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [hω,eventually_ge_atTop k,hε0.eventually_lt_const he] with n hn hk hN
  have H : dist (Y k (s n) ω) (Z k ω)<ε n := by
    have hn' : ¬ ε n≤dist (Y k (s n) ω) (Z k ω) := by simpa only [E,if_pos hk,mem_setOf_eq] using hn
    exact lt_of_not_ge hn'
  exact H.trans hN

theorem all_subseq_ae_encodable {ι Ω : Type*} [Encodable ι] [Inhabited ι] [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : ι→ℕ→Ω→ℝ} {Z : ι→Ω→ℝ}
    (h : ∀ k,TendstoInMeasure μ (Y k) atTop (Z k)) :
    ∃ s : ℕ→ℕ, StrictMono s ∧
      ∀ᵐ ω ∂μ,∀ k,Tendsto (fun n=>Y k (s n) ω) atTop (𝓝 (Z k ω)) := by
  let dec (n : ℕ) := (Encodable.decode (α:=ι) n).getD default
  obtain ⟨s,hs,hS⟩ := all_subseq_ae μ (fun k=>h (dec k))
  refine ⟨s,hs,?_⟩
  filter_upwards [hS] with ω H
  intro k
  simpa [dec] using H (Encodable.encode k)

end SpanRanking
