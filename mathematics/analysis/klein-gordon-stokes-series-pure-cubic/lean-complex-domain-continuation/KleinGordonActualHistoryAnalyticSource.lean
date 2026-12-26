import KleinGordonHistoryEntireSource

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

def historySourceCoeff (c : ℕ→ℂ) : ℕ→ℂ
  | 0=>0
  | n+1=>c n

def historyKernelCoeff (c : ℕ→ℂ) (n : ℕ) : ℂ := c n*((n+3:ℕ):ℂ)

theorem historySourceCoeff_growth (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) :
    ∀ n,‖historySourceCoeff c n‖≤L^(n+1) := by
  intro n
  cases n with
  | zero => simp [historySourceCoeff];linarith
  | succ n => exact (hc n).trans (pow_le_pow_right₀ hL (by omega))

theorem historyKernelCoeff_growth (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) :
    ∀ n,‖historyKernelCoeff c n‖≤(3*L)^(n+1) := by
  intro n
  have hthree : ((n+3:ℕ):ℝ)≤(3:ℝ)^(n+1) := by
    induction n with
    | zero => norm_num
    | succ n ih => push_cast at ih ⊢;rw [pow_succ];nlinarith
  rw [historyKernelCoeff,norm_mul,Complex.norm_natCast,mul_pow,mul_comm (3^(n+1))]
  exact mul_le_mul (hc n) hthree (by positivity) (by positivity)

noncomputable def actualHistorySource (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (c : ℕ→ℂ) :
    HistorySpace a→HistorySpace T :=
  (historySeries a T ha hT (historySourceCoeff c)).sum

noncomputable def actualHistoryKernel (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (c : ℕ→ℂ) :
    HistorySpace a→HistorySpace T :=
  (historySeries a T ha hT (historyKernelCoeff c)).sum

theorem actualHistorySource_entire (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (c : ℕ→ℂ)
    (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) (u : HistorySpace a) :
    AnalyticAt ℂ (actualHistorySource a T ha hT c) u :=
  historySeries_entire a T ha hT (historySourceCoeff c) L hL (historySourceCoeff_growth c L hL hc) u

theorem actualHistoryKernel_entire (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (c : ℕ→ℂ)
    (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) (u : HistorySpace a) :
    AnalyticAt ℂ (actualHistoryKernel a T ha hT c) u :=
  historySeries_entire a T ha hT (historyKernelCoeff c) (3*L) (by linarith) (historyKernelCoeff_growth c L hL hc) u

theorem actualHistoryKernel_matches (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (c : ℕ→ℂ)
    (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) (u : HistorySpace a) (t : Icc 0 T) :
    actualHistoryKernel a T ha hT c u t=rayDerivativeKernel c (segmentCutoff a ha u) t :=
  historySeries_matches_actual a T ha hT (historyKernelCoeff c) (3*L) (by linarith) (historyKernelCoeff_growth c L hL hc) u t

theorem actualHistorySource_matches (a T : ℝ) (ha : 0≤a) (hT : 0≤T) (c : ℕ→ℂ)
    (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) (u : HistorySpace a) (t : Icc 0 T) :
    actualHistorySource a T ha hT c u t=rayNonlinear c (segmentCutoff a ha u) t := by
  rw [actualHistorySource,historySeries_matches_actual a T ha hT _ L hL (historySourceCoeff_growth c L hL hc)]
  let Q := max L (max T ‖u‖)
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hTQ : T≤Q := (le_max_left _ _).trans (le_max_right _ _)
  have huQ : ‖u‖≤Q := (le_max_right _ _).trans (le_max_right _ _)
  let g := segmentCutoff a ha u
  have hcoeff : ∀ n, ‖c n‖≤Q^(n+1) :=
    fun n=>(hc n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  let d : ℕ→Wiener := fun n=>historySourceCoeff c n • rayFold g (n+2) t
  have htail : Summable (fun n=>d (n+1)) := by
    exact rayNonlinear_summable g (segmentCutoff_BI a ha u) (segmentCutoff_causal a ha u)
      c Q hQ (fun s _=>(segmentCutoff_bound a ha u s).trans huQ) hcoeff t ⟨t.2.1,t.2.2.trans hTQ⟩
  have hs := (summable_nat_add_iff 1).1 htail
  have hz : ∑ n∈Finset.range 1,d n=0 := by simp [d,historySourceCoeff]
  have hshift : ∑' n,d (n+1)=∑' n,d n := by simpa only [hz,zero_add] using hs.sum_add_tsum_nat_add 1
  exact hshift.symm

end KGActual
#print axioms KGActual.actualHistorySource_entire
#print axioms KGActual.actualHistoryKernel_entire
#print axioms KGActual.actualHistorySource_matches
#print axioms KGActual.actualHistoryKernel_matches
