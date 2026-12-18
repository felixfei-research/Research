import GibbsDLRSummable
open scoped BigOperators
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

theorem varying_heat_bath_integral_error (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (z : ℤ) (g : Cc) (μ : ℕ → Measure Configuration) (hμ : ∀ n,IsProbabilityMeasure (μ n)) :
    Tendsto (fun n =>
      (∫ x, generalPairHeatBathTest a ha z g x ∂μ n) -
      (∫ x, finitePairHeatBathTest (fun r : Fin (n+1) => a r.val) z g x ∂μ n)) atTop
      (nhds (0:ℝ)) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α:=Configuration))
    g.continuous.norm.continuousOn
  let K := ‖g x‖+1
  have hK : 0<K := by dsimp [K]; positivity
  have hgBound (y : Configuration) : ‖g y‖≤K := by
    have hh := hx (mem_univ y)
    change ‖g y‖≤‖g x‖ at hh
    exact hh.trans (le_add_of_nonneg_right zero_le_one)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (Metric.tendstoUniformly_iff.mp (finitePairKernel_uniform a ha z))
    (ε/(4*K)) (by positivity)
  filter_upwards [ht] with n hn
  letI := hμ n
  let U := generalPairHeatBathTest a ha z g
  let V := finitePairHeatBathTest (fun r : Fin (n+1)=>a r.val) z g
  have hInt : (∫ x,U x ∂μ n) - (∫ x,V x ∂μ n) = ∫ x,U x - V x ∂μ n := by
    exact (integral_sub (μ:=μ n)
      (U.continuous.integrable_of_hasCompactSupport U.hasCompactSupport)
      (V.continuous.integrable_of_hasCompactSupport V.hasCompactSupport)).symm
  change dist ((∫ x,U x ∂μ n)-(∫ x,V x ∂μ n)) 0 < ε
  rw [hInt,dist_zero_right]
  have hp (x : Configuration) : ‖U x-V x‖≤ε/2 := by
    let P := generalPairKernel a z x
    let Q := infiniteFinitePairKernel (fun r : Fin (n+1)=>a r.val) z x
    let G := g (update x z true)
    let H := g (update x z false)
    change ‖(P*G+(1-P)*H)-(Q*G+(1-Q)*H)‖≤_
    rw [show (P*G+(1-P)*H)-(Q*G+(1-Q)*H)=(Q-P)*(H-G) by ring,norm_mul]
    have hPQ : ‖Q-P‖≤ε/(4*K) := le_of_lt (by simpa [← dist_eq_norm,dist_comm,P,Q] using hn x)
    have hGH : ‖H-G‖≤2*K := by
      have hG : ‖G‖≤K := hgBound (update x z true)
      have hH : ‖H‖≤K := hgBound (update x z false)
      exact (norm_sub_le _ _).trans (by linarith)
    calc
      _ ≤ ε/(4*K)*(2*K) := mul_le_mul hPQ hGH (norm_nonneg _) (by positivity)
      _ = _ := by field_simp <;> norm_num
  have hI := norm_integral_le_of_norm_le_const (μ:=μ n) (Eventually.of_forall hp)
  have hh : ‖∫ x,U x-V x ∂μ n‖≤ε/2 := by simpa using hI
  linarith

theorem actual_stationary_summable_pair_single_site (F : Ultrafilter ℕ)
    (hF : (F:Filter ℕ)≤atTop) (a : ℕ→ℝ) (ha0 : a 0=0)
    (ha : Summable (fun r=>|a r|)) :
    ∃ ν : Measure Configuration, IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧
      ∀ (z : ℤ) (S : Finset ℤ) (g : Cc)
        (_hg : ∀ x y : Configuration, (∀ j∈S,x j=y j) → g x=g y),
          (∫ x,generalPairHeatBathTest a ha z g x ∂ν) = ∫ x,g x ∂ν := by
  have hf (n : ℕ) := actual_stationary_finite_pair_site_limit F hF
    (fun r : Fin (n+1)=>a r.val) (by simpa)
  choose μ hμ hs hlim htest using hf
  obtain ⟨ν,hν,ht⟩ := exists_actual_weak_ultralimit F μ hμ
  letI := hν
  refine ⟨ν,hν,weak_ultralimit_stationary F μ hs ν ht,?_⟩
  intro z S g hg
  have hd := (varying_heat_bath_integral_error a ha z g μ hμ).mono_left hF
  have he (n : ℕ) :
      ((∫ x,generalPairHeatBathTest a ha z g x ∂μ n) - ∫ x,g x ∂μ n) =
      ((∫ x,generalPairHeatBathTest a ha z g x ∂μ n) -
        ∫ x,finitePairHeatBathTest (fun r : Fin (n+1)=>a r.val) z g x ∂μ n) :=
    congrArg ((∫ x,generalPairHeatBathTest a ha z g x ∂μ n) - ·) (htest n z S g hg).symm
  have hh := ((ht (generalPairHeatBathTest a ha z g)).sub (ht g)).congr he
  exact sub_eq_zero.mp (tendsto_nhds_unique hh hd)
#print axioms actual_stationary_summable_pair_single_site
end GibbsFit.Binary

