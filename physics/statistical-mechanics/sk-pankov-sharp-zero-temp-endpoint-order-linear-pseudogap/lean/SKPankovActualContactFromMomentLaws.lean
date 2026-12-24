import SKPankovActualBridgeDensityRatios

/-! Exact moment differentiations in the original full-support contact
argument. The finite-time Itô moment derivative laws are explicit
inputs; the quadratic and cubic contact identities and original
differentiated contact formula are derived, not assumed. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

theorem actual_contact_and_derivative_from_moment_laws
    (a b : ℝ) (γ γp : ℝ → ℝ) (p m A B D₃ : ℝ → ℝ → ℝ)
    (hγ : ∀ r∈Ioo a b,HasDerivAt γ (γp r) r)
    (hDensityNorm : ∀ r∈Ioo a b,(∫ z,p r z)=1)
    (hpI : ∀ r∈Ioo a b,Integrable (p r))
    (hm2I : ∀ r∈Ioo a b,Integrable (fun z=>p r z*(m r z)^2))
    (hFullSupport : ∀ r∈Ioo a b,(∫ z,p r z*(m r z)^2)=r)
    (hItoM2 : ∀ r∈Ioo a b,HasDerivAt (fun t=>∫ z,p t z*(m t z)^2)
      (∫ z,p r z*(A r z)^2) r)
    (hItoA2 : ∀ r∈Ioo a b,HasDerivAt (fun t=>∫ z,p t z*(A t z)^2)
      ((∫ z,p r z*(B r z)^2)-2*γ r*(∫ z,p r z*(A r z)^3)) r)
    (hItoB2 : ∀ r∈Ioo a b,HasDerivAt (fun t=>∫ z,p t z*(B t z)^2)
      ((∫ z,p r z*(D₃ r z)^2)-6*γ r*(∫ z,p r z*(A r z*(B r z)^2))) r)
    (hItoA3 : ∀ r∈Ioo a b,HasDerivAt (fun t=>∫ z,p t z*(A t z)^3)
      (3*(∫ z,p r z*(A r z*(B r z)^2))-3*γ r*(∫ z,p r z*(A r z)^4)) r) :
    (∀ r∈Ioo a b,(∫ z,(1-(m r z)^2)*p r z)=1-r) ∧
    (∀ r∈Ioo a b,(∫ z,p r z*(A r z)^2)=1) ∧
    (∀ r∈Ioo a b,(∫ z,p r z*(B r z)^2)=2*γ r*(∫ z,p r z*(A r z)^3)) ∧
    (∀ r∈Ioo a b,2*γp r*(∫ z,p r z*(A r z)^3)=
        (∫ z,p r z*(D₃ r z)^2)-12*γ r*(∫ z,p r z*(A r z*(B r z)^2))+
          6*(γ r)^2*(∫ z,p r z*(A r z)^4)) := by
  let M₂ (r : ℝ) := ∫ z,p r z*(m r z)^2
  let A₂ (r : ℝ) := ∫ z,p r z*(A r z)^2
  let A₃ (r : ℝ) := ∫ z,p r z*(A r z)^3
  let A₄ (r : ℝ) := ∫ z,p r z*(A r z)^4
  let B₂ (r : ℝ) := ∫ z,p r z*(B r z)^2
  let D₂ (r : ℝ) := ∫ z,p r z*(D₃ r z)^2
  let AB₂ (r : ℝ) := ∫ z,p r z*(A r z*(B r z)^2)
  have hC (r : ℝ) (hr : r∈Ioo a b) : (∫ z,(1-(m r z)^2)*p r z)=1-r := by
    calc
      _ = ∫ z,p r z-p r z*(m r z)^2 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z=>by ring)
      _ = (∫ z,p r z)-(∫ z,p r z*(m r z)^2) := integral_sub (hpI r hr) (hm2I r hr)
      _ = _ := by rw [hDensityNorm r hr,hFullSupport r hr]
  have hA₂ (r : ℝ) (hr : r∈Ioo a b) : A₂ r=1 := by
    have hEq : M₂ =ᶠ[𝓝 r] id := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      exact hFullSupport t ht
    have hD : HasDerivAt id (A₂ r) r := (hItoM2 r hr).congr_of_eventuallyEq hEq.symm
    exact hD.unique (hasDerivAt_id r)
  have hB₂ (r : ℝ) (hr : r∈Ioo a b) : B₂ r=2*γ r*A₃ r := by
    have hEq : A₂ =ᶠ[𝓝 r] (fun _=>1) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      exact hA₂ t ht
    have hD : HasDerivAt (fun _=>1) (B₂ r-2*γ r*A₃ r) r :=
      (hItoA2 r hr).congr_of_eventuallyEq hEq.symm
    exact sub_eq_zero.mp (hD.unique (hasDerivAt_const r (1:ℝ)))
  refine ⟨hC,hA₂,hB₂,?_⟩
  intro r hr
  have hEq : B₂ =ᶠ[𝓝 r] (fun t=>2*γ t*A₃ t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact hB₂ t ht
  have hD := ((hγ r hr).const_mul 2).mul (hItoA3 r hr)
  have hD' : HasDerivAt B₂ (2*γp r*A₃ r+2*γ r*(3*AB₂ r-3*γ r*A₄ r)) r :=
    hD.congr_of_eventuallyEq hEq
  have hEqual := (hItoB2 r hr).unique hD'
  change D₂ r-6*γ r*AB₂ r=2*γp r*A₃ r+2*γ r*(3*AB₂ r-3*γ r*A₄ r) at hEqual
  change 2*γp r*A₃ r=D₂ r-12*γ r*AB₂ r+6*(γ r)^2*A₄ r
  linear_combination -hEqual

#print axioms actual_contact_and_derivative_from_moment_laws

end
end SKPankov
