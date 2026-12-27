import ScottIvriiInnerCellGeometry
import ScottIvriiInnerExactPowers
import ScottPhysicalCellVolume

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 850000

/-- Exact consequence of the external Ivrii 1908.05478v6
Corollary 1.4(i) with F,G from (1.13)-(1.14), restricted to
the physical B4 cells used here. The small-radius branch has
Z^-1 <= a <=18/Z; the other is the actual half-annulus. The
published theorem is an external input, not proved by Lean here. -/
structure IvriiInnerCorollaryInput {ι:Type*}
    (rho:X→ℝ)(model:ι→X→ℝ)(R:ι→X)(Z κ δ A:ℝ):Prop where
  comparison:∀ m p a,Z⁻¹≤a→a≤Z^(-(1:ℝ)/2-κ)→
    ball p (4/Z)⊆ball (R m) a→
    (a≤18/Z ∨ ball p (4/Z)⊆ball (R m) a \ ball (R m) (a/2))→
    IntegrableOn (fun x=>|rho x-model m x|) (ball p (4/Z)) ∧
    (∫ x in ball p (4/Z),|rho x-model m x|)≤
      A*(Real.sqrt (ivriiF Z a κ δ)*Real.sqrt ((volume (ball p (4/Z))).toReal)+ivriiG Z a κ δ)

def ivriiInnerAdapterCoeff (A:ℝ):ℝ:=125*A*max 1 (Real.sqrt tagFourVolume)

theorem ivrii_inner_adapter_coeff_pos {A:ℝ}(hA:0<A):
    0< ivriiInnerAdapterCoeff A:=by
  unfold ivriiInnerAdapterCoeff
  exact mul_pos (mul_pos (by norm_num) hA) (zero_lt_one.trans_le (le_max_left _ _))

/-- From the precise cited two-case Corollary 1.4 to the actual
inner normalized B4 raw error, including geometry, exact physical
change of variables, explicit constants and all four powers. -/
theorem ivrii_inner_raw_adapter {ι:Type*}
    (rho:X→ℝ)(model:ι→X→ℝ)(R:ι→X){Z κ δ A:ℝ}
    (hZ:1≤Z)(hκ:κ≤(1:ℝ)/100)(hLarge:10≤Z^((11:ℝ)/25))(hA:0<A)
    (hRho:Measurable rho)(hModel:∀ m,Measurable (model m))
    (data:IvriiInnerCorollaryInput rho model R Z κ δ A):
    ∀ m p,dist p (R m)≤ innerRadius Z→
      let ℓ:=1+Z*dist p (R m)
      let d:=scaledDensity rho p (1/Z)
      let e:=scaledDensity (model m) p (1/Z)
      IntegrableOn (fun x=>|d x-e x|) (ball (0:X) 4) ∧
      (∫ x in ball (0:X) 4,|d x-e x|)≤ ivriiInnerAdapterCoeff A*innerRawError Z ℓ κ δ:=by
  intro m p hInner
  dsimp only
  let ℓ:=dist p (R m)
  let L:=1+Z*ℓ
  let a:=ivriiInnerRadius Z ℓ
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hL:1≤L:=by dsimp [L,ℓ];nlinarith [mul_nonneg hz.le (dist_nonneg : 0≤dist p (R m))]
  have hG:=ivrii_inner_cell_geometry hz p (R m)
  dsimp only at hG
  have hUpper:=ivrii_inner_radius_budget hZ (dist_nonneg:0≤dist p (R m)) hInner hκ hLarge
  obtain ⟨ha,hlo,hBall,hShell⟩:=hG
  obtain ⟨hI,hErr⟩:=data.comparison m p a hlo hUpper hBall hShell
  have hScale:=physical_scaled_density_error (one_div_pos.mpr hz) p 4 rho (model m) hRho (hModel m)
    (by simpa [one_div,mul_comm (Z⁻¹) 4,div_eq_mul_inv] using hI)
  refine ⟨hScale.1,?_⟩
  rw [hScale.2,show (1/Z)*4=4/Z by ring]
  rw [inner_physical_cell_volume hz p] at hErr
  have hv:0≤tagFourVolume:=tag_four_volume_pos.le
  have hF:0≤ ivriiF Z a κ δ:=by unfold ivriiF;positivity
  have hG0:0≤ ivriiG Z a κ δ:=by unfold ivriiG;positivity
  have hs:Real.sqrt (ivriiF Z a κ δ)*Real.sqrt (tagFourVolume*Z^(-(3:ℝ)))=
    Real.sqrt tagFourVolume*Real.sqrt (ivriiF Z a κ δ*Z^(-(3:ℝ))):=by
    rw [Real.sqrt_mul hv,Real.sqrt_mul hF]
    ring
  rw [hs] at hErr
  let C:=max 1 (Real.sqrt tagFourVolume)
  have hC:0≤C:=zero_le_one.trans (le_max_left _ _)
  have hPower:=ivrii_inner_raw_power_budget hz hL κ δ
  change Real.sqrt (ivriiF Z a κ δ*Z^(-(3:ℝ)))+ivriiG Z a κ δ≤125*innerRawError Z L κ δ at hPower
  calc
    _≤A*(Real.sqrt tagFourVolume*Real.sqrt (ivriiF Z a κ δ*Z^(-(3:ℝ)))+ivriiG Z a κ δ):=hErr
    _≤A*(C*(Real.sqrt (ivriiF Z a κ δ*Z^(-(3:ℝ)))+ivriiG Z a κ δ)):=by
      apply mul_le_mul_of_nonneg_left _ hA.le
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) hG0)
    _≤A*(C*(125*innerRawError Z L κ δ)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower hC) hA.le
    _=_:=by unfold ivriiInnerAdapterCoeff;dsimp [C,L,ℓ];ring

end
end ScottKinetic
#print axioms ScottKinetic.ivrii_inner_adapter_coeff_pos
#print axioms ScottKinetic.ivrii_inner_raw_adapter
