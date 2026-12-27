import ScottPhysicalDensityLocalHolder
import ScottGrowingCoreDirectRaw

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3

/-- Physical density mass is controlled directly by the original B4
raw comparison, with no independent tag graph or mass witness. -/
theorem physical_density_mass_le_raw (d e:X→ℝ)
    (hD:IntegrableOn d (ball (0:X) 4))
    (hE:IntegrableOn e (ball (0:X) 4))
    (hErr:IntegrableOn (fun x=>|d x-e x|) (ball (0:X) 4)):
    (∫ x in ball (0:X) 4,d x)≤(∫ x in ball (0:X) 4,e x)+(∫ x in ball (0:X) 4,|d x-e x|):=by
  rw [←integral_add hE hErr]
  exact integral_mono hD (hE.add hErr) (fun x=>by change d x≤e x+|d x-e x|;linarith [le_abs_self (d x-e x)])

theorem physical_density_holder_budget (d:X→ℝ){K M:ℝ}
    (hK:0≤K)(h:PhysicalDensityHolder d K)
    (hM:(∫ x in ball (0:X) 4,d x)≤M):
    (0≤d 0 ∧ d 0≤K*M) ∧
    ∀ y∈ball (0:X) 1,|d y-d 0|≤K*M*Real.sqrt (dist y 0):=by
  have hKM:=mul_le_mul_of_nonneg_left hM hK
  exact ⟨⟨h.1.1,h.1.2.trans hKM⟩,fun y hy=>(h.2 y hy).trans
    (mul_le_mul_of_nonneg_right hKM (Real.sqrt_nonneg _))⟩

/-- Exact local normalized-cell input from actual B4 density
regularity and model center/Hölder bounds. No error at B1 is assumed. -/
theorem actual_raw_density_holder_difference_cell (d e:X→ℝ){K B C E M:ℝ}
    (hK:0≤K)(hM:0≤M)(hD:PhysicalDensityHolder d K)
    (hMass:(∫ x in ball (0:X) 4,d x)≤B*M)
    (hModel:0≤e 0 ∧ e 0≤C*M)
    (hModelH:∀ y∈ball (0:X) 1,|e y-e 0|≤C*M*Real.sqrt (dist y 0))
    (hI:IntegrableOn (fun x=>|d x-e x|) (ball (0:X) 4))
    (hE:(∫ x in ball (0:X) 4,|d x-e x|)≤E):
    NormalizedCell (fun x=>d x-e x) ((K*B+C)*M) E:=by
  have H:=physical_density_holder_budget d hK hD hMass
  have hB1:=ScottFourier.raw_error_b1_from_b4 d e hI
  refine ⟨?_,?_,hB1.1,hB1.2.trans hE⟩
  · calc
      _≤|d 0|+|e 0|:=by simpa [sub_eq_add_neg] using abs_add_le (d 0) (-e 0)
      _≤K*(B*M)+C*M:=by rw [abs_of_nonneg H.1.1,abs_of_nonneg hModel.1]; exact add_le_add H.1.2 hModel.2
      _=_:=by ring
  · intro y hy
    rw [show d y-e y-(d 0-e 0)=(d y-d 0)-(e y-e 0) by ring]
    calc
      _≤|d y-d 0|+|e y-e 0|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (d y-d 0) (-(e y-e 0))
      _≤K*(B*M)*Real.sqrt (dist y 0)+C*M*Real.sqrt (dist y 0):=
        add_le_add (H.2 y hy) (hModelH y hy)
      _=_:=by ring

/-- The two model cells supply only original local raw mass/test
bounds, center lower bounds, and model-only regularity. The actual
many-particle density Hölder estimate is supplied by the physical
Hamiltonian theorem, not a model estimate. -/
structure RawScottModelInputs {ι:Type*}(rho:X→ℝ)(model:ι→X→ℝ)
    (nucleus:ι→X)(Z ε κ δ c B A C:ℝ):Prop where
  inner:∀ m p,dist p (nucleus m)≤ScottActual.coreRadius Z ε→
    dist p (nucleus m)≤ScottActual.innerRadius Z→
      let L:=1+Z*dist p (nucleus m)
      let M:=L^(-(3:ℝ)/2)
      let d:=scaledDensity rho p (1/Z)
      let e:=scaledDensity (model m) p (1/Z)
      c*M≤e 0 ∧ e 0≤C*M ∧
      (∀ y∈ball (0:X) 1,|e y-e 0|≤C*M*Real.sqrt (dist y 0)) ∧
      IntegrableOn e (ball (0:X) 4) ∧ (∫ x in ball (0:X) 4,e x)≤B*M ∧
      IntegrableOn (fun y=>|d y-e y|) (ball (0:X) 4) ∧
      (∫ y in ball (0:X) 4,|d y-e y|)≤A*innerRawError Z L κ δ
  outer:∀ m p,dist p (nucleus m)≤ScottActual.coreRadius Z ε→
    ScottActual.innerRadius Z≤dist p (nucleus m)→
      let ℓ:=dist p (nucleus m)
      let d:=scaledDensity rho p (outerScale Z ℓ)
      let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
      c≤e ∧ e≤C ∧
      IntegrableOn (fun _ :X=>e) (ball (0:X) 4) ∧
      (∫ _ in ball (0:X) 4,e)≤B ∧
      IntegrableOn (fun y=>|d y-e|) (ball (0:X) 4) ∧
      (∫ y in ball (0:X) 4,|d y-e|)≤A*outerError Z ℓ δ

/-- Derive the exact raw comparison interface from the actual
many-particle mass-based Hölder estimate and model-only data. -/
theorem growing_core_raw_from_physical_holder {ι:Type*}
    (rho:X→ℝ)(model:ι→X→ℝ)(nucleus:ι→X)
    {Z ε κ δ c B A C K:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)
    (hδ:0≤δ)(hc:0<c)(hA:0≤A)(hK:0≤K)
    (hI:∀ p a,IntegrableOn (scaledDensity rho p a) (ball (0:X) 4))
    (hInner:∀ m p,dist p (nucleus m)≤ coreRadius Z ε→dist p (nucleus m)≤ innerRadius Z→
      PhysicalDensityHolder (scaledDensity rho p (1/Z)) K)
    (hOuter:∀ m p,dist p (nucleus m)≤ coreRadius Z ε→innerRadius Z≤dist p (nucleus m)→
      PhysicalDensityHolder (scaledDensity rho p (outerScale Z (dist p (nucleus m)))) K)
    (data:RawScottModelInputs rho model nucleus Z ε κ δ c B A C):
    GrowingCoreRawPhysicalInputs rho model nucleus Z ε κ δ c
      (K*ScottFourier.rawMassUniformCoeff B A+C) A:=by
  constructor
  · intro m p hp hi
    let L:=1+Z*dist p (nucleus m)
    let M:=L^(-(3:ℝ)/2)
    obtain ⟨hL,hLen⟩:=inner_cell_length_bound hZ (dist_nonneg : 0≤dist p (nucleus m)) hi
    have hM:0≤M:=Real.rpow_nonneg hL.le _
    obtain ⟨hlo,hup,hH,he,hMass,hErr,hErrB⟩:=data.inner m p hp hi
    have hBudget:=ScottFourier.inner_raw_mass_budget (B:=B) hZ hL hLen hκ hδ hA
    have hDmass:=physical_density_mass_le_raw _ _ (hI p (1/Z)) he hErr
    have hDmass':(∫ x in ball (0:X) 4,scaledDensity rho p (1/Z) x)≤ScottFourier.rawMassUniformCoeff B A*M:=
      hDmass.trans ((add_le_add hMass hErrB).trans hBudget)
    have HH:=actual_raw_density_holder_difference_cell _ _ hK hM (hInner m p hp hi) hDmass'
      ⟨(mul_nonneg hc.le hM).trans hlo,hup⟩ hH hErr hErrB
    exact ⟨hlo,HH⟩
  · intro m p hp hlo
    let ℓ:=dist p (nucleus m)
    let d:=scaledDensity rho p (outerScale Z ℓ)
    let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
    obtain ⟨hc',hup,he,hMass,hErr,hErrB⟩:=data.outer m p hp hlo
    have hBudget:=ScottFourier.outer_raw_mass_budget (B:=B) hZ hδ hε hlo hp hA
    have hDmass:=physical_density_mass_le_raw d (fun _=>e) (hI p (outerScale Z ℓ)) he hErr
    have hDmass':(∫ x in ball (0:X) 4,d x)≤ScottFourier.rawMassUniformCoeff B A*1:=
      hDmass.trans ((add_le_add hMass hErrB).trans hBudget)
    have hCp:0≤C:=hc.le.trans (hc'.trans hup)
    have HH:=actual_raw_density_holder_difference_cell d (fun _=>e) hK (show 0≤(1:ℝ) by norm_num)
      (hOuter m p hp hlo) hDmass' ⟨hc.le.trans hc',by simpa using hup⟩
      (fun y hy=>by simp;positivity) hErr hErrB
    exact ⟨hc',by simpa using HH⟩

end
end ScottKinetic
#print axioms ScottKinetic.physical_density_mass_le_raw
#print axioms ScottKinetic.actual_raw_density_holder_difference_cell
#print axioms ScottKinetic.growing_core_raw_from_physical_holder
