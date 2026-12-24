import BOActualCircleDifferentialCompression
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Actual Hardy Fourier head-tail decomposition. Square summability
of c and n c implies absolute summability and an arbitrarily small
relative D-bound for the genuine Fourier series on the circle.
This is the explicit estimate used before Kato–Rellich. -/
set_option maxHeartbeats 2600000
noncomputable section
open Filter Topology Finset
open scoped BigOperators ComplexConjugate
namespace BOActual

theorem actual_infinite_Cauchy_Schwarz (a b:ℕ→ℝ) (ha:∀ n,0≤a n) (hb:∀ n,0≤b n)
    (hA:Summable (fun n=>(a n)^2)) (hB:Summable (fun n=>(b n)^2)):
    Summable (fun n=>a n*b n) ∧
      (∑' n,a n*b n)≤Real.sqrt (∑' n,(a n)^2)*Real.sqrt (∑' n,(b n)^2) := by
  have hbN N:(∑ n ∈ range N,a n*b n)≤Real.sqrt (∑' n,(a n)^2)*Real.sqrt (∑' n,(b n)^2):=by
    refine (Real.sum_mul_le_sqrt_mul_sqrt (range N) a b).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (hA.sum_le_tsum _ fun _ _=>sq_nonneg _))
      (Real.sqrt_le_sqrt (hB.sum_le_tsum _ fun _ _=>sq_nonneg _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨summable_of_sum_range_le (fun n=>mul_nonneg (ha n) (hb n)) hbN,
    Real.tsum_le_of_sum_range_le (fun n=>mul_nonneg (ha n) (hb n)) hbN⟩

def actualFourierTailWeight (N:ℕ):ℝ:=∑' n:ℕ,(((n+N+1:ℕ):ℝ)^2)⁻¹

theorem actual_fourier_tail_weight_summable (N:ℕ):
    Summable (fun n:ℕ=>(((n+N+1:ℕ):ℝ)^2)⁻¹) := by
  have h:Summable (fun n:ℕ=>((n:ℝ)^2)⁻¹):=Real.summable_nat_pow_inv.mpr (by decide)
  simpa only [Nat.add_assoc] using (summable_nat_add_iff (N+1)).mpr h

theorem actual_fourier_tail_weight_tendsto :
    Tendsto actualFourierTailWeight atTop (𝓝 0) := by
  have h:Summable (fun n:ℕ=>((n:ℝ)^2)⁻¹):=Real.summable_nat_pow_inv.mpr (by decide)
  have hT:Tendsto (fun N:ℕ=>∑' n:ℕ,(((n+N:ℕ):ℝ)^2)⁻¹) atTop (𝓝 0):=
    tendsto_sum_nat_add (fun n:ℕ=>((n:ℝ)^2)⁻¹)
  simpa only [actualFourierTailWeight,Nat.add_assoc,Function.comp_def] using hT.comp (tendsto_add_atTop_nat 1)

theorem actual_fourier_head_tail_estimate (c:ℕ→ℂ) (N:ℕ)
    (hc:Summable (fun n=>‖c n‖^2))
    (hd:Summable (fun n:ℕ=>((n:ℝ)*‖c n‖)^2)):
    Summable (fun n=>‖c n‖) ∧
    (∑' n,‖c n‖)≤Real.sqrt (N+1:ℕ)*Real.sqrt (∑' n,‖c n‖^2)+
      Real.sqrt (actualFourierTailWeight N)*Real.sqrt (∑' n:ℕ,((n:ℝ)*‖c n‖)^2) := by
  let a (n:ℕ):ℝ:=((n+N+1:ℕ):ℝ)⁻¹
  let b (n:ℕ):ℝ:=((n+N+1:ℕ):ℝ)*‖c (n+N+1)‖
  have ha:∀ n,0≤a n:=fun _=>by unfold a;positivity
  have hb:∀ n,0≤b n:=fun _=>by unfold b;positivity
  have hA:Summable (fun n=>(a n)^2):=by
    simpa only [a,inv_pow,zpow_neg,zpow_natCast] using actual_fourier_tail_weight_summable N
  have hB:Summable (fun n=>(b n)^2):=by
    simpa only [b,Nat.add_assoc] using (summable_nat_add_iff (N+1)).mpr hd
  have hab n:a n*b n=‖c (n+N+1)‖:=by
    unfold a b
    rw [←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hCS:=actual_infinite_Cauchy_Schwarz a b ha hb hA hB
  have hTail:Summable (fun n=>‖c (n+N+1)‖):=hCS.1.congr hab
  have hs:Summable (fun n=>‖c n‖):=(summable_nat_add_iff (N+1)).mp (by simpa only [Nat.add_assoc] using hTail)
  refine ⟨hs,?_⟩
  have hHead:(∑ n ∈ range (N+1),‖c n‖)≤Real.sqrt (N+1:ℕ)*Real.sqrt (∑' n,‖c n‖^2):=by
    have h:=Real.sum_mul_le_sqrt_mul_sqrt (range (N+1)) (fun _=>1) (fun n=>‖c n‖)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hc.sum_le_tsum _ fun _ _=>sq_nonneg _)) (Real.sqrt_nonneg _))
  have hTailSq:(∑' n,(b n)^2)≤∑' n:ℕ,((n:ℝ)*‖c n‖)^2:=by
    have he:=hd.sum_add_tsum_nat_add (N+1)
    have hp:0≤∑ n ∈ range (N+1),((n:ℝ)*‖c n‖)^2:=sum_nonneg fun _ _=>sq_nonneg _
    rw [←he]
    exact le_add_of_nonneg_left hp
  have hWeight:(∑' n,(a n)^2)=actualFourierTailWeight N:=by
    unfold actualFourierTailWeight
    congr 1
    funext n
    simp [a,inv_pow]
  have hTbound:(∑' n,‖c (n+N+1)‖)≤
      Real.sqrt (actualFourierTailWeight N)*Real.sqrt (∑' n:ℕ,((n:ℝ)*‖c n‖)^2):=by
    have h:=hCS.2
    simp_rw [hab,hWeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTailSq) (Real.sqrt_nonneg _))
  rw [←hs.sum_add_tsum_nat_add (N+1)]
  exact add_le_add hHead (by simpa only [Nat.add_assoc] using hTbound)

def actualHardyFourierSeries (c:ℕ→ℂ) (t:ℝ):ℂ:=∑' n,c n*(actualCirclePoint t)^n

theorem actual_fourier_series_uniform_relative_D_bound (c:ℕ→ℂ) (ε:ℝ) (hε:0<ε)
    (hc:Summable (fun n=>‖c n‖^2))
    (hd:Summable (fun n:ℕ=>((n:ℝ)*‖c n‖)^2)):
    ∃ C≥0,∀ t,‖actualHardyFourierSeries c t‖≤
      C*Real.sqrt (∑' n,‖c n‖^2)+ε*Real.sqrt (∑' n:ℕ,((n:ℝ)*‖c n‖)^2) := by
  have hT: Tendsto (fun N=>Real.sqrt (actualFourierTailWeight N)) atTop (𝓝 0):=by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp actual_fourier_tail_weight_tendsto
  obtain ⟨N,hN⟩:= (eventually_atTop.1 ((tendsto_order.1 hT).2 ε hε))
  obtain ⟨hs,hBound⟩:=actual_fourier_head_tail_estimate c N hc hd
  refine ⟨Real.sqrt (N+1:ℕ),Real.sqrt_nonneg _,fun t=>?_⟩
  have hNorm n:‖c n*(actualCirclePoint t)^n‖=‖c n‖:=by rw [norm_mul,norm_pow,actual_circle_point_norm,one_pow,mul_one]
  have hS:Summable (fun n=>‖c n*(actualCirclePoint t)^n‖):=hs.congr fun n=>(hNorm n).symm
  unfold actualHardyFourierSeries
  calc
    _≤∑' n,‖c n*(actualCirclePoint t)^n‖:=norm_tsum_le_tsum_norm hS
    _=∑' n,‖c n‖:=tsum_congr hNorm
    _≤_:=hBound.trans (add_le_add_left (mul_le_mul_of_nonneg_right (hN N le_rfl).le (Real.sqrt_nonneg _)) _)

#print axioms BOActual.actual_infinite_Cauchy_Schwarz
#print axioms BOActual.actual_fourier_tail_weight_summable
#print axioms BOActual.actual_fourier_tail_weight_tendsto
#print axioms BOActual.actual_fourier_head_tail_estimate
#print axioms BOActual.actual_fourier_series_uniform_relative_D_bound
end BOActual
