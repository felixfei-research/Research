import ScottTFRelaxedEuler

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

/-- Interior relaxed-mass minimum has exactly zero chemical potential.
This is an actual statement for the Coulomb TF functional, independent
of a pre-existing Euler equation. -/
theorem tf_relaxed_actual_euler_complementarity {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k N:ℝ)
    {f:X→ℝ}(hf:TFDensity f)(hslack:(∫ x,f x)<N)
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)≤N→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    (∀ᵐ x:X ∂volume,0≤tfEulerField R α Z k f x) ∧
    (∀ᵐ x:X ∂volume,0<f x→tfEulerField R α Z k f x=0):=by
  let P:=tfEulerField R α Z k f
  have hscale:(∀ c:ℝ,0≤c→TFDensity (fun x=>c*f x)):=by
    intro c hc
    exact ⟨fun x=>mul_nonneg hc (hf.nonneg x),measurable_const.mul hf.meas,hf.int.const_mul c,hf.lp.const_mul c⟩
  have h0:=tf_relaxed_min_euler_test R α Z k N hf (hscale 0 le_rfl) hslack hMin
  have h2:=tf_relaxed_min_euler_test R α Z k N hf (hscale 2 (by norm_num)) hslack hMin
  change (∫ x,P x*f x)≤∫ x,P x*(0*f x) at h0
  change (∫ x,P x*f x)≤∫ x,P x*(2*f x) at h2
  simp only [zero_mul,mul_zero,integral_zero] at h0
  have hE:(fun x=>P x*(2*f x))=fun x=>2*(P x*f x):=by funext x;ring
  rw [hE,integral_const_mul] at h2
  have hZero:(∫ x,P x*f x)=0:=by linarith
  have hp:=tf_euler_measurable R α Z k hf
  have Hnull:∀ n:ℕ,(volume:Measure X) (Metric.ball (0:X) n ∩ {x | P x<0})=0:=by
    intro n
    let S:=Metric.ball (0:X) n ∩ {x | P x<0}
    have hs:MeasurableSet S:=measurableSet_ball.inter (measurableSet_lt hp measurable_const)
    have hstop:(volume:Measure X) S≠⊤:=ne_of_lt ((measure_mono (Set.inter_subset_left : S⊆Metric.ball (0:X) n)).trans_lt measure_ball_lt_top)
    by_contra hs0
    obtain ⟨hg,hm,hpos⟩:=tf_uniform_set_test S hs hs0 hstop (show (0:ℝ)<1 by norm_num)
    let g:=S.indicator (fun _=>1/((volume:Measure X) S).toReal)
    change TFDensity g at hg
    change ∀ x∈S,0<g x at hpos
    have hi:=tf_euler_test_integrable R α Z k hf hg
    have hD:Integrable (fun x=>-(P x*g x)):=hi.neg
    have hNon:∀ x:X,0≤ -(P x*g x):=by
      intro x
      by_cases hx:x∈S
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hx.2.le (hg.nonneg x))
      · simp [g,Set.indicator_of_notMem hx]
    have hSupp:S⊆Function.support (fun x=>-(P x*g x)):=by
      intro x hx
      exact (neg_pos.mpr (mul_neg_of_neg_of_pos hx.2 (hpos x hx))).ne'
    have hPos:0<∫ x,-(P x*g x):=(integral_pos_iff_support_of_nonneg hNon hD).mpr
      ((pos_iff_ne_zero.mpr hs0).trans_le (measure_mono hSupp))
    rw [integral_neg] at hPos
    have H:=tf_relaxed_min_euler_test R α Z k N hf hg hslack hMin
    change (∫ x,P x*f x)≤∫ x,P x*g x at H
    rw [hZero] at H
    linarith
  have hAE:∀ᵐ x:X ∂volume,0≤P x:=by
    rw [ae_iff]
    have hs:({x:X | ¬0≤P x}) = ⋃ n:ℕ,Metric.ball (0:X) n ∩ {x | P x<0}:=by
      ext x
      simp only [Set.mem_setOf_eq,not_le,Set.mem_iUnion,Set.mem_inter_iff]
      constructor
      · intro hx
        obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:X))
        exact ⟨n,Metric.mem_ball.mpr hn,hx⟩
      · rintro ⟨n,_,hn⟩; exact hn
    rw [hs,measure_iUnion_null_iff]
    exact Hnull
  have hNon:∀ᵐ x:X ∂volume,0≤P x*f x:=hAE.mono (fun x hx=>mul_nonneg hx (hf.nonneg x))
  have hProd:∀ᵐ x:X ∂volume,P x*f x=0:=(integral_eq_zero_iff_of_nonneg_ae hNon (tf_euler_test_integrable R α Z k hf hf)).mp hZero
  refine ⟨hAE,?_⟩
  filter_upwards [hProd] with x hx
  intro hpos
  exact (mul_eq_zero.mp hx).resolve_right hpos.ne'

end
end ScottKinetic
#print axioms ScottKinetic.tf_relaxed_actual_euler_complementarity
