import LondonActualWeakDirectionalCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

/-- The original cusp-containing normalized hydrogen cutoff is a
globally Lipschitz compact function, not a substitute smooth wave. -/
theorem actual_london_cutoff_atomic_lipschitz_compact
    (hDim:Module.finrank ℝ E=3)(χ χ':ℝ→ℝ)(hχ:Continuous χ)(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)(hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    {J:ℝ}(hJ:0≤J)(hJd:∀t,|χ' t|≤J){s:ℝ}(hs:0<s):
    let φ:=londonGroundCutOrbital μ χ s
    HasCompactSupport φ ∧ ∃C:NNReal,LipschitzWith C φ:=by
  intro φ
  let c:=Real.sqrt (londonHydrogenMass μ)*Real.sqrt (londonGroundCutMass μ χ s)
  let k:=fun r:ℝ=>χ (r/s)/c
  let d:=fun r:ℝ=>(χ' (r/s)/s)/c
  let f:=fun r:ℝ=>Real.exp (-r)*k r
  have hCut:=actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs
  have hc:0<c:=mul_pos (Real.sqrt_pos.2 (actual_london_hydrogen_mass_pos μ hDim)) (Real.sqrt_pos.2 hCut.1.1)
  have hkd:∀r,HasDerivAt k (d r) r:=by
    intro r
    convert ((hD (r/s)).comp r ((hasDerivAt_id r).div_const s)).div_const c using 1
    dsimp [d];ring
  have hEq:φ=fun x:E=>f ‖x‖:=by
    funext x
    unfold φ f k c londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw
    field_simp
  have hd:∀r,HasDerivAt f (Real.exp (-r)*(d r-k r)) r:=london_hydrogen_profile_derivative k d hkd
  let C:ℝ:=(J/s+1)/c
  have hC:0≤C:=by unfold C;positivity
  have hBound:∀r∈Ici (0:ℝ),‖deriv f r‖≤C:=by
    intro r hr
    rw [(hd r).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have he:Real.exp (-r)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    have h1:|d r-k r|≤C:=by
      have H:=abs_sub (d r) (k r)
      unfold d k at H
      rw [abs_div,abs_div,abs_div,abs_of_pos hs,abs_of_pos hc,abs_of_nonneg (hχ0 (r/s))] at H
      have h1:|χ' (r/s)|/s/c≤J/s/c:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hJd _) hs.le) hc.le
      have h2:χ (r/s)/c≤1/c:=div_le_div_of_nonneg_right (hχ1 _) hc.le
      have h3:J/s/c+1/c=C:=by unfold C;ring
      linarith
    calc
      _≤1*|d r-k r|:=mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _≤C:=by simpa using h1
  refine ⟨HasCompactSupport.intro (isCompact_closedBall (0:E) (s/10)) (fun x hx=>hCut.2.2.2 x (le_of_not_ge (fun hh=>hx (by simpa [mem_closedBall,dist_zero_right] using hh)))),?_⟩
  refine ⟨⟨C,hC⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm,hEq]
  have H:‖f ‖x‖-f ‖y‖‖≤C*‖‖x‖-‖y‖‖:=
    (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_deriv_le (fun r _=>(hd r).differentiableAt) hBound (norm_nonneg y) (norm_nonneg x)
  rw [Real.norm_eq_abs] at H
  exact H.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hC)

/-- The true nuclear-cusp orbital, with its original normalization, has
actual weak square-integrable Cartesian derivatives. In particular
the R20/R23 differential kinetic expression now agrees with its H¹
weak first derivatives at the one-atom level. -/
theorem actual_london_cutoff_atomic_weak_H1
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)(hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0){J:ℝ}(hJ:0≤J)(hJd:∀t,|χ' t|≤J){s:ℝ}(hs:0<s):
    let φ:=londonGroundCutOrbital μ χ s
    MemLp φ 2 μ ∧ ∀j:I,MemLp (fun x:E=>londonAtomicSlope φ x (b j)) 2 μ ∧
      londonWeakDirectional μ (b j) φ (fun x=>londonAtomicSlope φ x (b j)):=by
  intro φ
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  obtain ⟨hcs,C,hL⟩:=actual_london_cutoff_atomic_lipschitz_compact μ hDim χ χ' hχ hD hχ0 hχ1 hχin hχout hJ hJd hs
  obtain ⟨hLp,hDif,hSl,_,_⟩:=actual_london_cutoff_atomic_form_domain μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs
  refine ⟨hLp,?_⟩
  intro j
  refine ⟨hSl j,actual_london_weak_directional_of_compact μ (b j) φ (fun x=>londonAtomicSlope φ x (b j)) hL.continuous hcs (london_compact_lipschitz_direction_inc _ _ ⟨C,hL⟩) ?_⟩
  have hAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff];simpa using measure_singleton (μ:=μ) (0:E)
  filter_upwards [hAE] with x hx
  unfold londonAtomicSlope
  apply DifferentiableAt.hasDerivAt
  have H:DifferentiableAt ℝ φ (x+(0:ℝ)•b j):=by simpa using hDif x hx
  exact H.comp 0 (actual_london_affine_deriv x (b j) 0).differentiableAt

#print axioms actual_london_cutoff_atomic_lipschitz_compact
#print axioms actual_london_cutoff_atomic_weak_H1
end
end LondonLower
