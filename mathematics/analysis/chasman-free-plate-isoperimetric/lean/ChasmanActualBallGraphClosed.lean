import ChasmanActualBallJetCauchy

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal InnerProductSpace
set_option maxHeartbeats 1200000

lemma plate_L2_inner_integral {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f g:X→ℝ}(hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫x,f x*g x ∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  change inner ℝ (hf.toLp f x) (hg.toLp g x)=_
  rw [hx,hy];simp [mul_comm]

lemma plate_L2_self_toLp {X:Type*}[MeasurableSpace X]{μ:Measure X}(u:Lp ℝ 2 μ):
    (Lp.memLp u).toLp (⇑u)=u:=by
  apply Lp.ext
  exact (Lp.memLp u).coeFn_toLp

lemma plate_L2_test_tendsto {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (F:ℕ→X→ℝ)(hF:∀n,MemLp (F n) 2 μ)(u:Lp ℝ 2 μ)
    (hlim:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 u))
    (g:X→ℝ)(hg:MemLp g 2 μ):
    Tendsto (fun n=>∫x,F n x*g x ∂μ) atTop (𝓝 (∫x,u x*g x ∂μ)):=by
  have H:Tendsto (fun n=>⟪(hF n).toLp (F n),hg.toLp g⟫_ℝ) atTop (𝓝 ⟪u,hg.toLp g⟫_ℝ):=
    hlim.inner tendsto_const_nhds
  simp_rw [plate_L2_inner_integral] at H
  rw [←plate_L2_self_toLp u,plate_L2_inner_integral] at H
  exact H

lemma plate_L2_mass_tendsto {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (F:ℕ→X→ℝ)(hF:∀n,MemLp (F n) 2 μ)(u:Lp ℝ 2 μ)
    (hlim:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 u)):
    Tendsto (fun n=>∫x,(F n x)^2 ∂μ) atTop (𝓝 (∫x,(u x)^2 ∂μ)):=by
  have H:=hlim.norm.pow 2
  change Tendsto (fun n=>‖(hF n).toLp (F n)‖^2) atTop (𝓝 (‖u‖^2)) at H
  simp_rw [plate_memLp_norm_sq] at H
  rw [←plate_L2_self_toLp u,plate_memLp_norm_sq] at H
  exact H

/-- The actual distributional weak derivative is a closed graph under
separate strong L² convergence of the function and its derivative. -/
theorem plate_ball_weak_partial_closed {d:ℕ}(j:Fin d)
    (F D:ℕ→(Fin d→ℝ)→ℝ)
    (hF:∀n,MemLp (F n) 2 (volume.restrict (actualOriginBall d)))
    (hD:∀n,MemLp (D n) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀n,PlateWeakPartialOn (actualOriginBall d) j (F n) (D n))
    (u v:Lp ℝ 2 (volume.restrict (actualOriginBall d)))
    (h1:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 u))
    (h2:Tendsto (fun n=>(hD n).toLp (D n)) atTop (𝓝 v)):
    PlateWeakPartialOn (actualOriginBall d) j (⇑u) (⇑v):=by
  intro φ hφ hS hSub
  let μ:=volume.restrict (actualOriginBall d)
  have hφL:MemLp φ 2 μ:=by
    change MemLp φ 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall hφ.continuous
  have hφDL:MemLp (platePartial φ j) 2 μ:=by
    change MemLp (platePartial φ j) 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have HL:=plate_L2_test_tendsto F hF u h1 (platePartial φ j) hφDL
  have HR: Tendsto (fun n=> -(∫x,D n x*φ x ∂μ)) atTop (𝓝 (-(∫x,v x*φ x ∂μ))):=
    (plate_L2_test_tendsto D hD v h2 φ hφL).neg
  have E:(fun n=>∫x,F n x*platePartial φ j x ∂μ)=(fun n=> -(∫x,D n x*φ x ∂μ)):=by
    funext n; exact hW n φ hφ hS hSub
  rw [←E] at HR
  exact tendsto_nhds_unique HL HR

#print axioms plate_L2_test_tendsto
#print axioms plate_L2_mass_tendsto
#print axioms plate_ball_weak_partial_closed
end
end ChasmanFreePlate
