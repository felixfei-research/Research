import RobinDivergentPairCompact
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1200000
variable {X:Type*} [MeasurableSpace X]
theorem lp_strong_ae_subseq (μ:Measure X) (f:ℕ→Lp ℝ 2 μ) (g:Lp ℝ 2 μ)
    (h:Tendsto f atTop (𝓝 g)) :∃ φ:ℕ→ℕ,StrictMono φ ∧ ∀ᵐ x ∂μ,Tendsto (fun n=>f (φ n) x) atTop (𝓝 (g x)) := by
  have H:=tendsto_iff_norm_sub_tendsto_zero.mp h
  have H':Tendsto (fun n=>ENNReal.ofReal ‖f n-g‖) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  have hE (n:ℕ):ENNReal.ofReal ‖f n-g‖=eLpNorm ((f n: X→ℝ)-(g:X→ℝ)) 2 μ:=by
    rw [ofReal_norm,Lp.enorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  simp_rw [hE] at H'
  exact (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0)
    (fun n=>Lp.aestronglyMeasurable (f n)) (Lp.aestronglyMeasurable g) H').exists_seq_tendsto_ae
theorem lp_joint_strong_ae_subseq (μ:Measure X) {N:ℕ} (f:ℕ→Fin N→Lp ℝ 2 μ) (g:Fin N→Lp ℝ 2 μ)
    (h:∀ i,Tendsto (fun n=>f n i) atTop (𝓝 (g i))) :
    ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∀ᵐ x ∂μ,∀ i,Tendsto (fun n=>f (φ n) i x) atTop (𝓝 (g i x)) := by
  let P (i:Fin N) (φ:ℕ→ℕ):Prop:=∀ᵐ x ∂μ,Tendsto (fun n=>f (φ n) i x) atTop (𝓝 (g i x))
  have H (i:Fin N) (φ:ℕ→ℕ) (hφ:StrictMono φ):∃ ψ:ℕ→ℕ,StrictMono ψ ∧ P i (φ∘ψ):=
    lp_strong_ae_subseq μ (fun n=>f (φ n) i) (g i) ((h i).comp hφ.tendsto_atTop)
  have H' (i:Fin N) (φ ψ:ℕ→ℕ) (hψ:StrictMono ψ) (hp:P i φ):P i (φ∘ψ):=
    hp.mono fun x hx=>hx.comp hψ.tendsto_atTop
  obtain ⟨φ,hφ,hP⟩:=finite_joint_subsequence P H H'
  exact ⟨φ,hφ,ae_all_iff.mpr hP⟩
#print axioms lp_strong_ae_subseq
#print axioms lp_joint_strong_ae_subseq
end RobinFull
