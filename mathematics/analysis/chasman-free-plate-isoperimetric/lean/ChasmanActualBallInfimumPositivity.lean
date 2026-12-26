import ChasmanActualBallPoincare

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 300000

/-- The actual weak-H² form is integrable for every admissible graph,
including mixed and trace terms. -/
theorem plate_weak_energy_integrable {d:ℕ}{Ω:Set (Fin d→ℝ)}{σ τ:ℝ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:PlateWeakH2 Ω F G H):
    IntegrableOn (plateWeakEnergy σ τ G H) Ω volume := by
  let μ:Measure (Fin d→ℝ):=volume.restrict Ω
  have hHL(j k:Fin d):MemLp (H j k) 2 μ:=hH.2.2.1 j k
  have hGL(j:Fin d):MemLp (G j) 2 μ:=hH.2.1 j
  have HT:MemLp (fun x=>∑j,H j j x) 2 μ:=by
    convert memLp_finset_sum' (Finset.univ:Finset (Fin d)) (fun j _=>hHL j j) using 1
    funext x; simp only [Finset.sum_apply]
  have HS:Integrable (fun x=>∑j,∑k,(H j k x)^2) μ:=by
    convert integrable_finset_sum' (Finset.univ:Finset (Fin d)) (fun j _=>integrable_finset_sum' (Finset.univ:Finset (Fin d)) (fun k _=>(hHL j k).integrable_sq)) using 1
    funext x; simp only [Finset.sum_apply]
  have GS:Integrable (fun x=>∑j,(G j x)^2) μ:=by
    convert integrable_finset_sum' (Finset.univ:Finset (Fin d)) (fun j _=>(hGL j).integrable_sq) using 1
    funext x; simp only [Finset.sum_apply]
  exact ((HS.const_mul (1-σ)).add (HT.integrable_sq.const_mul σ)).add (GS.const_mul τ)

/-- The actual first free-plate weak-H² Rayleigh infimum on the ball
is strictly positive. This removes the first of the two prior external
spectral premises with a wholly distributional Poincaré argument. -/
theorem plate_actual_ball_rayleigh_positive {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    0<plateFirstRayleigh (actualOriginBall d) σ τ := by
  let Ω:=actualOriginBall d
  let μ:Measure (Fin d→ℝ):=volume.restrict Ω
  let C:ℝ:=8*(2:ℝ)^d
  have hC:0<C:=by unfold C;positivity
  have hS:(plateRayleighSet Ω σ τ).Nonempty:=by
    let i:Fin d:=⟨0,by omega⟩
    have hH:=actual_ball_affine_weak_H2 hd i
    have hm:0<(∫x in Ω,(x i)^2):=by
      rw [show Ω=actualOriginBall d from rfl,actual_ball_coordinate_sq_integral (by omega:0<d)]
      exact div_pos (actual_ball_volume_positive d) (by positivity)
    refine ⟨(∫x in Ω,plateWeakEnergy σ τ (fun j _=>actualDelta i j) (fun _ _ _=>0) x)/(∫x in Ω,(x i)^2),?_⟩
    exact ⟨fun x=>x i,fun j _=>actualDelta i j,fun _ _ _=>0,hH,actual_ball_coordinate_mean i,hm,rfl⟩
  have hLower:τ/C≤plateFirstRayleigh Ω σ τ:=by
    unfold plateFirstRayleigh
    apply le_csInf hS
    intro a ha
    obtain ⟨F,G,H,hH,hmean,hmass,rfl⟩:=ha
    have hP:=plate_actual_ball_mean_zero_poincare hd F G hH.1 hH.2.1 hH.2.2.2.1 hmean
    change (∫x,F x^2 ∂μ)≤C*(∑j,∫x,(G j x)^2 ∂μ) at hP
    have hI:Integrable (plateWeakEnergy σ τ G H) μ:=plate_weak_energy_integrable hH
    have hGInt:Integrable (fun x=>∑j,(G j x)^2) μ:=by
      convert integrable_finset_sum' (Finset.univ:Finset (Fin d)) (fun j _=>(hH.2.1 j).integrable_sq) using 1
      funext x; simp only [Finset.sum_apply]
    have HE:=integral_mono (hGInt.const_mul τ) hI (fun x=>show τ*(∑j,(G j x)^2)≤plateWeakEnergy σ τ G H x by
      let m:Fin d→Fin d→ℝ:=fun j k=>H j k x
      have h:=actual_bending_coercive hσ hσ' m
      have hsq:0≤actualHessSq m:=by unfold actualHessSq;positivity
      have hb:0≤actualBending σ m:=(mul_nonneg h.1.le hsq).trans h.2
      change τ*(∑j,(G j x)^2)≤actualBending σ m+τ*(∑j,(G j x)^2)
      linarith)
    rw [integral_const_mul,integral_finset_sum _ (fun j _=>(hH.2.1 j).integrable_sq)] at HE
    apply (le_div_iff₀ hmass).2
    change τ/C*(∫x,F x^2 ∂μ)≤∫x,plateWeakEnergy σ τ G H x ∂μ
    have hBound:=mul_le_mul_of_nonneg_left hP (div_nonneg hτ.le hC.le)
    have E:τ/C*(C*(∑j,∫x,(G j x)^2 ∂μ))=τ*(∑j,∫x,(G j x)^2 ∂μ):=by rw [←mul_assoc,div_mul_cancel₀ _ hC.ne']
    rw [E] at hBound
    exact hBound.trans HE
  exact (div_pos hτ hC).trans_le hLower

#print axioms plate_actual_ball_rayleigh_positive
end
end ChasmanFreePlate
