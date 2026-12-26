import ChasmanActualWeakH2Main

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 1900000

/-- The usual positive-mass, mean-zero weak H² Rayleigh quotient set,
with the actual physical Euclidean form and all weak derivatives. -/
def plateRayleighSet {d:ℕ} (Ω:Set (Fin d→ℝ)) (σ τ:ℝ) : Set ℝ :=
  {a | ∃ (F:(Fin d→ℝ)→ℝ) (G:Fin d→(Fin d→ℝ)→ℝ)
      (H:Fin d→Fin d→(Fin d→ℝ)→ℝ),
      PlateWeakH2 Ω F G H ∧ (∫ x in Ω,F x)=0 ∧ 0<(∫ x in Ω,(F x)^2) ∧
      a=(∫ x in Ω,plateWeakEnergy σ τ G H x)/(∫ x in Ω,(F x)^2)}

def plateFirstRayleigh {d:ℕ} (Ω:Set (Fin d→ℝ)) (σ τ:ℝ) : ℝ :=
  sInf (plateRayleighSet Ω σ τ)

/-- Full physical form nonnegativity for arbitrary real jets, including
negative Poisson ratio. -/
theorem plate_weak_energy_nonneg {d:ℕ} {σ τ:ℝ} (hτ:0≤τ)
    (hσ:σ<1) (hσ':0<1+((d:ℝ)-1)*σ)
    (G:Fin d→(Fin d→ℝ)→ℝ) (H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
    (x:Fin d→ℝ):
    0≤plateWeakEnergy σ τ G H x := by
  let m:Fin d→Fin d→ℝ:=fun j k=>H j k x
  have h:=actual_bending_coercive hσ hσ' m
  have hsq:0≤actualHessSq m:=by unfold actualHessSq; positivity
  have hb:0≤actualBending σ m:=(mul_nonneg h.1.le hsq).trans h.2
  change 0≤actualBending σ m+τ*(∑ j,(G j x)^2)
  exact add_nonneg hb (mul_nonneg hτ (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))

theorem plateRayleighSet_bddBelow {d:ℕ} (Ω:Set (Fin d→ℝ)) {σ τ:ℝ}
    (hτ:0≤τ) (hσ:σ<1) (hσ':0<1+((d:ℝ)-1)*σ):
    BddBelow (plateRayleighSet Ω σ τ) := by
  refine ⟨0,?_⟩
  intro a ha
  obtain ⟨F,G,H,_,_,hm,rfl⟩:=ha
  exact div_nonneg (integral_nonneg (plate_weak_energy_nonneg hτ hσ hσ' G H)) hm.le

theorem plate_first_rayleigh_lower {d:ℕ} (Ω:Set (Fin d→ℝ)) {σ τ:ℝ}
    (hτ:0≤τ) (hσ:σ<1) (hσ':0<1+((d:ℝ)-1)*σ)
    (F:(Fin d→ℝ)→ℝ) (G:Fin d→(Fin d→ℝ)→ℝ)
    (H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
    (hH:PlateWeakH2 Ω F G H) (hmean:(∫ x in Ω,F x)=0):
    plateFirstRayleigh Ω σ τ*(∫ x in Ω,(F x)^2)≤∫ x in Ω,plateWeakEnergy σ τ G H x := by
  have hm:0≤(∫ x in Ω,(F x)^2):=integral_nonneg (fun _=>sq_nonneg _)
  rcases eq_or_lt_of_le hm with hz|hp
  · rw [←hz,mul_zero]
    exact integral_nonneg (plate_weak_energy_nonneg hτ hσ hσ' G H)
  · have Hmem:(∫ x in Ω,plateWeakEnergy σ τ G H x)/(∫ x in Ω,(F x)^2)∈plateRayleighSet Ω σ τ :=
      ⟨F,G,H,hH,hmean,hp,rfl⟩
    exact (le_div_iff₀ hp).mp (csInf_le (plateRayleighSet_bddBelow Ω hτ hσ hσ') Hmem)

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- The regular-profile zero at the centre follows from the actual q
regularity and the exact relation rho = r(A + r q), not a supplied
normalization. -/
theorem actual_origin_zero : M.ρ 0=0 := by
  have hρ:ContinuousOn M.ρ (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).1.continuousAt.continuousWithinAt
  have hA:ContinuousOn M.A (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).2.continuousAt.continuousWithinAt
  have hq:ContinuousOn M.q (Icc 0 1):=by
    have H:=M.Jqcont.add (continuousOn_const.mul M.Iqcont : ContinuousOn (fun r => M.γ*radialQ M.I M.Id r) (Icc 0 1))
    exact H.congr (fun r _ => M.actual_q_split r)
  have hC:ContinuousOn (fun r:ℝ=>r*(M.A r+r*M.q r)) (Icc 0 1):=
    continuousOn_id.mul (hA.add (continuousOn_id.mul hq))
  have hEq:EqOn M.ρ (fun r:ℝ=>r*(M.A r+r*M.q r)) (Ioc 0 1):=by
    intro r hr
    unfold q radialQ radialB
    field_simp [hr.1.ne']
    <;> ring
  have H:=hEq.of_subset_closure hρ hC Ioc_subset_Icc_self (by rw [closure_Ioc zero_ne_one])
  simpa using H (by norm_num : (0:ℝ)∈Icc 0 1)

/-- Chasman unit-radius isoperimetric comparison for the actual H²
variational infimum, including strict equality classification. The
remaining relation to the ball first eigenvalue is the explicit
classical regular degree-one ball spectral realization and its
frequency, shear and eigenmode identities, not trial admissibility,
coordinate derivatives, energy comparison or the Rayleigh variational
argument. -/
theorem actual_free_plate_rayleigh_infimum_relative
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω C:ℝ} (hC:0<C)
    (hσ:c=((d:ℝ)-1)*σ) (hσlo: -1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hω:ω=s*(s+τ)) (hAff:ω≤actualAffineBallRayleigh d τ C)
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1)
    (Ω:Set (Fin d→ℝ)) (hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω) (hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualCenteredUnitBall (0:Fin d→ℝ)))
    (hEigen:∀ i:Fin d,
      (∫ x in actualCenteredUnitBall (0:Fin d→ℝ),actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x i)=
        ω*(∫ x in actualCenteredUnitBall (0:Fin d→ℝ),actualPlateTrialMass M.extρ x i)):
    plateFirstRayleigh Ω σ τ≤ω ∧
    (plateFirstRayleigh Ω σ τ=ω→∃ y,Ω=actualCenteredUnitBall y) ∧
      ∃ y:Fin d→ℝ,∀ i,(∫ x in Ω,actualRadialTrial M.extρ (x-y) i)=0 := by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hpos:0<1+((d:ℝ)-1)*σ:=by
    have HH: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [HH]
  apply M.actual_free_plate_weakH2_lebesgue_relative hd hs hτ hCJ hCI hC hσ hσlo hσhi hω hAff hShear M.actual_origin_zero Ω hΩ hbounded hnonempty hVol
  · exact plate_first_rayleigh_lower Ω hτ.le hσhi hpos
  · exact hEigen

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_origin_zero
#print axioms plate_weak_energy_nonneg
#print axioms plate_first_rayleigh_lower
#print axioms ActualRegularBesselMode.actual_free_plate_rayleigh_infimum_relative
end
end ChasmanFreePlate
