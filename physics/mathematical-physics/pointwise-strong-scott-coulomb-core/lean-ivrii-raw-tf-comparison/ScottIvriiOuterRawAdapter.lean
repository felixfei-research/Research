import ScottIvriiOuterPowers
import ScottPhysicalCellL1Change

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 850000

/-- First branch of the external Ivrii equation (5.7),
arXiv:1906.00611v4, on the physical ball radius r and nearest
nucleus distance ℓ. All other conditions of the cited comparison
are the responsibility of the external theorem input. -/
structure IvriiOuterFirstBranchInput {ι:Type*}
    (rho tf:X→ℝ)(R:ι→X)(Z δ A:ℝ):Prop where
  comparison:∀ (m:ι) (p:X) (r:ℝ),
    let ℓ:=dist p (R m)
    (∀ j, ℓ ≤ dist p (R j)) →
    (Z^(-1:ℝ) ≤ ℓ) → (ℓ ≤ Z^(-(1:ℝ)/3)) →
    (Z^(-(5:ℝ)/18-δ)*ℓ^((5:ℝ)/6) ≤ r) → (r ≤ ℓ/2) →
    IntegrableOn (fun x=>|rho x-tf x|) (ball p r) ∧
    (∫ x in ball p r,|rho x-tf x|)≤
      A*(r^2*ℓ^(-(2:ℝ)/3)*Z^((11:ℝ)/9-δ/3)+r^3*Z*ℓ^(-2:ℝ))

/-- The cited first branch, exact physical change of variables,
and derived geometric inequalities give the normalized outer
rho-to-TF comparison at radius four. -/
theorem ivrii_outer_raw_tf_adapter {M:ℕ}
    (rho tf:X→ℝ)(R:Fin M→X){Z ε δ A:ℝ}
    (hZ:1≤Z)(hε:0<ε)(hδ:0≤δ)(hA:0<A)
    (hLarge:64≤Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j))
    (hRho:Measurable rho)(hTF:Measurable tf)
    (data:IvriiOuterFirstBranchInput rho tf R Z δ A):
    ∀ m p,dist p (R m)≤coreRadius Z ε→innerRadius Z≤dist p (R m)→
      let ℓ:=dist p (R m)
      let s:=outerScale Z ℓ
      let d:=scaledDensity rho p s
      let e:=scaledDensity tf p s
      IntegrableOn (fun x=>|d x-e x|) (ball (0:X) 4) ∧
      (∫ x in ball (0:X) 4,|d x-e x|)≤
        A*(16*(outerSmall Z ℓ δ)^((1:ℝ)/3)+64*(Z*ℓ)^(-(1:ℝ)/2)):=by
  intro m p hhi hlo
  dsimp only
  let ℓ:=dist p (R m)
  let s:=outerScale Z ℓ
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hℓ:0<ℓ:=(Real.rpow_pos_of_pos hz _).trans_le hlo
  have hs:0<s:=Real.sqrt_pos.mpr (div_pos hℓ hz)
  have hG:=physical_outer_geometry_from_separation R hz hLarge hSep m p hhi hlo
  obtain ⟨hNear,hScale⟩:=hG
  have hGeom:=ivrii_outer_radius_geometry hZ hε hδ hlo hhi
  obtain ⟨hLo,hHi,hLowR⟩:=hGeom
  have hUpper:4*s≤ℓ/2:=by change 8*s≤ℓ at hScale;linarith
  obtain ⟨hI,hErr⟩:=data.comparison m p (4*s) hNear hLo hHi hLowR hUpper
  have hInt:IntegrableOn (fun x=>|rho x-tf x|) (ball p (s*4)):=by simpa [mul_comm s 4] using hI
  have h:=physical_scaled_density_error hs p 4 rho tf hRho hTF hInt
  refine ⟨h.1,?_⟩
  rw [h.2,mul_comm s 4]
  change (∫ x in ball p (4*s),|rho x-tf x|)≤_
  rw [←ivrii_outer_first_branch_exact hz hℓ δ]
  exact hErr

end
end ScottKinetic
#print axioms ScottKinetic.ivrii_outer_raw_tf_adapter
