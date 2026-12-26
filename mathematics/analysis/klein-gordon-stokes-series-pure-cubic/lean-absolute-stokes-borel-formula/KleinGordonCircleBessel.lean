import KleinGordonFiniteCircleParseval

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral Finset
namespace KGActual
set_option maxHeartbeats 1400000

/-- Uniform finite partial sums from an absolutely summable circle series.
The majorant is allowed to vary with angle; this makes the radial Hardy
estimate usable without assuming square-integrability of boundary values. -/
theorem circle_bessel_majorant (b : ℕ→ℂ) (F : ℝ→ℂ) (g : ℝ→ℝ)
    (hb : Summable (fun j=>‖b j‖))
    (hF : ∀ θ,HasSum (fun m=>b m*circleChar (m:ℤ) θ) (F θ))
    (hg : ∀ᵐ θ ∂volume.restrict (Icc 0 (2*Real.pi)),‖F θ‖≤g θ)
    (hg0 : ∀ᵐ θ ∂volume.restrict (Icc 0 (2*Real.pi)),0≤g θ)
    (hi : IntervalIntegrable (fun θ=>(g θ+1)^2) volume 0 (2*Real.pi)) (N : ℕ) :
    (2*Real.pi)*(∑ m ∈ range N,‖b m‖^2) ≤ ∫ θ : ℝ in 0..2*Real.pi,(g θ+1)^2 := by
  have hs := hb.hasSum.tendsto_sum_nat
  have hEv : ∀ᶠ k : ℕ in atTop, |(∑ m ∈ range k,‖b m‖) - (∑' m,‖b m‖)|<1 := by
    have h := hs.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    simpa only [Metric.mem_ball,Real.dist_eq] using h
  obtain ⟨k,hk⟩ := eventually_atTop.1 hEv
  let J := max N k
  have hJ : |(∑ m ∈ range J,‖b m‖) - (∑' m,‖b m‖)|<1 := hk J (le_max_right _ _)
  have hTail : (∑' m,‖b (m+J)‖)≤1 := by
    have he := hb.sum_add_tsum_nat_add J
    linarith [(abs_lt.mp hJ).1]
  have hpoly : ∀ θ,‖circlePolynomial b J θ-F θ‖≤1 := by
    intro θ
    let a := fun m : ℕ=>b m*circleChar (m:ℤ) θ
    have ha := (hF θ).summable
    have he := ha.sum_add_tsum_nat_add J
    rw [(hF θ).tsum_eq] at he
    change (circlePolynomial b J θ)+(∑' m,a (m+J))=F θ at he
    have he' : circlePolynomial b J θ-F θ= -(∑' m,a (m+J)) := by rw [←he];abel
    rw [he',norm_neg]
    have hnorm : ∀ m,‖a (m+J)‖=‖b (m+J)‖ := by intro m; simp [a,norm_mul,circleChar_norm]
    have htailN : Summable (fun m=>‖a (m+J)‖) := by simpa only [hnorm] using (summable_nat_add_iff J).2 hb
    exact (norm_tsum_le_tsum_norm htailN).trans (by simpa only [hnorm] using hTail)
  have hmon : ∀ᵐ θ ∂volume.restrict (Icc 0 (2*Real.pi)),‖circlePolynomial b J θ‖^2≤(g θ+1)^2 := by
    filter_upwards [hg,hg0] with θ h1 h0
    have hnorm := norm_add_le (circlePolynomial b J θ-F θ) (F θ)
    rw [sub_add_cancel] at hnorm
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hpoly θ]) 2
  have hiP : IntervalIntegrable (fun θ=>‖circlePolynomial b J θ‖^2) volume 0 (2*Real.pi) :=
    ((circlePolynomial_continuous b J).norm.pow 2).intervalIntegrable _ _
  have hp := intervalIntegral.integral_mono_ae_restrict (by positivity : (0:ℝ)≤2*Real.pi) hiP hi hmon
  rw [finite_circle_parseval] at hp
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0≤2*Real.pi)).trans hp
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left N k)) (fun _ _ _=>sq_nonneg _)

end KGActual
#print axioms KGActual.circle_bessel_majorant
