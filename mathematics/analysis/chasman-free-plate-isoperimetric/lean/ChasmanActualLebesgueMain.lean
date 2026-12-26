import ChasmanActualFreePlateMain
import ChasmanLebesgueGeometry

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 1600000
namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- On the actual Lebesgue space the geometric side of the Chasman
comparison needs only a nonempty bounded regular-open domain of the
same volume as the unit ball. The exact coordinate variational testing
and regular ball eigenfunction realization remain explicit. -/
theorem actual_free_plate_lebesgue_relative
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω ωΩ C:ℝ} (hC:0<C)
    (hσ:c=((d:ℝ)-1)*σ) (hσlo: -1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hω:ω=s*(s+τ)) (hAff:ω≤actualAffineBallRayleigh d τ C)
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1)
    (horig:M.ρ 0=0)
    (Ω:Set (Fin d→ℝ)) (hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω) (hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualCenteredUnitBall (0:Fin d→ℝ)))
    (hForm:∀ (y:Fin d→ℝ) (i:Fin d),
      IntegrableOn (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) Ω volume ∧
      IntegrableOn (fun x=>actualPlateTrialMass M.extρ (x-y) i) Ω volume ∧
      ((∫ x in Ω,actualRadialTrial M.extρ (x-y) i)=0→
        ωΩ*(∫ x in Ω,actualPlateTrialMass M.extρ (x-y) i)≤
          ∫ x in Ω,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i))
    (hBallForm:∀ (y:Fin d→ℝ) (i:Fin d),
      IntegrableOn (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) (actualCenteredUnitBall y) volume ∧
      IntegrableOn (fun x=>actualPlateTrialMass M.extρ (x-y) i) (actualCenteredUnitBall y) volume ∧
      ((∫ x in actualCenteredUnitBall y,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i)=
        ω*(∫ x in actualCenteredUnitBall y,actualPlateTrialMass M.extρ (x-y) i))):
    ωΩ≤ω ∧ (ωΩ=ω→∃ y,Ω=actualCenteredUnitBall y) ∧
      ∃ y:Fin d→ℝ,∀ i,(∫ x in Ω,actualRadialTrial M.extρ (x-y) i)=0 := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hop : IsOpen Ω := hΩ.symm ▸ isOpen_interior
  have hmeas := hop.measurableSet
  have hfin : volume Ω ≠ ⊤ := hbounded.measure_lt_top.ne
  have hpos : 0 < volume Ω := hop.measure_pos volume hnonempty
  obtain ⟨R,hR⟩:=hbounded.isCompact_closure.exists_bound_of_continuousOn
    (actual_radius_continuous (d:=d)).continuousOn
  have hSupp:∀ᵐ x ∂volume.restrict Ω,actualRadius x≤max 0 R:=by
    filter_upwards [ae_restrict_mem hmeas] with x hx
    have H:=hR x (subset_closure hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (actual_radius_nonneg _)] at H
    exact H.trans (le_max_right _ _)
  apply M.actual_free_plate_main_relative hd hs hτ hCJ hCI hC hσ hσlo hσhi hω hAff
    hShear horig volume Ω hmeas hfin hpos (le_max_left 0 R) hSupp ?_ ?_ ?_ hForm hBallForm
  · intro y
    rw [hVol]
    exact (actual_lebesgue_unit_volume_eq y).symm
  · exact actual_lebesgue_sphere_null
  · exact actual_lebesgue_domain_rigidity hΩ

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_free_plate_lebesgue_relative
end
end ChasmanFreePlate
