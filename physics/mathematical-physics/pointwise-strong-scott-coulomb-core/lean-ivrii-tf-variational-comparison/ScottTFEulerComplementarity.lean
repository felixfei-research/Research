import ScottTFEulerField

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1200000

/-- A genuine finite-volume constant test density, with its exact mass. -/
theorem tf_uniform_set_test (S:Set X)(hs:MeasurableSet S)(hs0:(volume:Measure X) S≠0)
    (hstop:(volume:Measure X) S≠⊤){N:ℝ}(hN:0<N):
    let g:=S.indicator (fun _=>N/((volume:Measure X) S).toReal)
    TFDensity g ∧ (∫ x,g x)=N ∧ ∀ x∈S,0<g x:=by
  dsimp only
  let a:=N/((volume:Measure X) S).toReal
  have hA:0<a:=div_pos hN (ENNReal.toReal_pos hs0 hstop)
  refine ⟨⟨?_,measurable_const.indicator hs,memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs a (Or.inr hstop)),
    memLp_indicator_const _ hs a (Or.inr hstop)⟩,?_,?_⟩
  · intro x;by_cases hx:x∈S <;> simp [Set.indicator, hx, hA.le, a]
  · change (∫ x,S.indicator (fun _=>a) x)=N
    rw [integral_indicator_const a hs,smul_eq_mul]
    dsimp [a,Measure.real]
    field_simp [(ENNReal.toReal_pos hs0 hstop).ne']
  · intro x hx
    rw [Set.indicator_of_mem hx]
    exact hA

/-- A fixed-mass physical TF minimizer has an actual constant Euler multiplier:
its variational field lies above that multiplier almost everywhere, and
agrees with it almost everywhere on the true positive-density set. -/
theorem tf_actual_euler_complementarity {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f:X→ℝ}
    (hf:TFDensity f)(hN:0<∫ x,f x)
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)=(∫ x,f x)→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    ∃ ν:ℝ, (∀ᵐ x:X ∂volume, ν≤tfEulerField R α Z k f x) ∧
      (∀ᵐ x:X ∂volume, 0<f x→tfEulerField R α Z k f x=ν) := by
  let P:=tfEulerField R α Z k f
  let N:=∫ x,f x
  let ν:=(∫ x,P x*f x)/N
  have hν:(∫ x,P x*f x)=ν*N:=by dsimp [ν,N];field_simp [hN.ne']
  have hp:=tf_euler_measurable R α Z k hf
  have Hnull:∀ n:ℕ,(volume:Measure X) (Metric.ball (0:X) n ∩ {x | P x<ν})=0:=by
    intro n
    let S:=Metric.ball (0:X) n ∩ {x | P x<ν}
    have hs:MeasurableSet S:=measurableSet_ball.inter (measurableSet_lt hp measurable_const)
    have hstop:(volume:Measure X) S≠⊤:=ne_of_lt ((measure_mono (Set.inter_subset_left : S⊆Metric.ball (0:X) n)).trans_lt measure_ball_lt_top)
    by_contra hs0
    obtain ⟨hg,hm,hpos⟩:=tf_uniform_set_test S hs hs0 hstop hN
    let g:=S.indicator (fun _=>N/((volume:Measure X) S).toReal)
    change TFDensity g at hg
    change (∫ x,g x)=N at hm
    change ∀ x∈S,0<g x at hpos
    have hi:=tf_euler_test_integrable R α Z k hf hg
    have hD:Integrable (fun x=>(ν-P x)*g x):=by
      convert (hg.int.const_mul ν).sub hi using 1
      funext x
      simp only [Pi.sub_apply]
      ring
    have hNon:∀ x:X,0≤(ν-P x)*g x:=by
      intro x
      by_cases hx:x∈S
      · exact mul_nonneg (sub_nonneg.mpr hx.2.le) (hg.nonneg x)
      · simp [g,Set.indicator_of_notMem hx]
    have hSupp:S⊆Function.support (fun x=>(ν-P x)*g x):=by
      intro x hx
      exact (mul_pos (sub_pos.mpr hx.2) (hpos x hx)).ne'
    have hPos:0<∫ x,(ν-P x)*g x:=(integral_pos_iff_support_of_nonneg hNon hD).mpr
      ((pos_iff_ne_zero.mpr hs0).trans_le (measure_mono hSupp))
    have hEq:(fun x=>(ν-P x)*g x)=fun x=>ν*g x-P x*g x:=by funext x;ring
    rw [hEq,integral_sub (hg.int.const_mul ν) hi,integral_const_mul,hm,←hν] at hPos
    have H:=tf_min_euler_test R α Z k hf hg hm hMin
    linarith
  have hAE:∀ᵐ x:X ∂volume, ν≤P x:=by
    rw [ae_iff]
    have hs:({x:X | ¬ν≤P x}) = ⋃ n:ℕ,Metric.ball (0:X) n ∩ {x | P x<ν}:=by
      ext x
      simp only [Set.mem_setOf_eq,not_le,Set.mem_iUnion,Set.mem_inter_iff]
      constructor
      · intro hx
        obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:X))
        exact ⟨n,Metric.mem_ball.mpr hn,hx⟩
      · rintro ⟨n,_,hn⟩; exact hn
    rw [hs,measure_iUnion_null_iff]
    exact Hnull
  have hI:=tf_euler_test_integrable R α Z k hf hf
  have hDiff:Integrable (fun x=>(P x-ν)*f x):=by
    convert hI.sub (hf.int.const_mul ν) using 1
    funext x
    simp only [Pi.sub_apply]
    ring
  have hNon:∀ᵐ x:X ∂volume, 0≤(P x-ν)*f x:=by
    filter_upwards [hAE] with x hx
    exact mul_nonneg (sub_nonneg.mpr hx) (hf.nonneg x)
  have hZero:(∫ x,(P x-ν)*f x)=0:=by
    have HE:(fun x=>(P x-ν)*f x)=fun x=>P x*f x-ν*f x:=by funext x;ring
    rw [HE,integral_sub hI (hf.int.const_mul ν),integral_const_mul,hν,sub_self]
  have hProd:∀ᵐ x:X ∂volume, (P x-ν)*f x=0 :=(integral_eq_zero_iff_of_nonneg_ae hNon hDiff).mp hZero
  refine ⟨ν,hAE,?_⟩
  filter_upwards [hProd] with x hx
  intro hpos
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hpos.ne')

end
end ScottKinetic
#print axioms ScottKinetic.tf_uniform_set_test
#print axioms ScottKinetic.tf_actual_euler_complementarity
