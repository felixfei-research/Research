import ScottIvriiInnerRawAdapter
import ScottIvriiOuterRawComplete

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 850000

/-- Assemble the actual normalized inner and outer error package
from the cited external Ivrii estimates and the TF and hydrogen
literature inputs. The normalized B4 bounds are conclusions. -/
theorem ivrii_raw_both {M:ℕ}
    (R:Fin M→X)(α:Fin M→ℝ)(rho tf d:X→ℝ)(ν:ℝ)
    {Z ε κ δ A B H T q:ℝ}
    (hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)(hA:0<A)(hB:0≤B)(hH:0≤H)
    (hq:0<q)(hLarge:64≤Z^((1:ℝ)/20))(hLargeInner:10≤Z^((11:ℝ)/25))
    (hTailLarge:T≤q*Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→Z^(-(1:ℝ)/3)≤dist (R i) (R j))
    (hSepCore:∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j))
    (ha:∀ j,q≤α j)(ha1:∀ j,α j≤1)(hTot:(∑ j,α j)≤1)
    (hRho:Measurable rho)(hTF:Measurable tf)(hd:Measurable d)
    (hScreen:∀ y,|tfScreen tf y|≤B*Z^((4:ℝ)/3))(hν:|ν|≤B*Z^((4:ℝ)/3))
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf ν y))
    (tail:HydrogenTailInput d H T)
    (inner:IvriiInnerCorollaryInput rho (fun j=>hydrogenPhysicalModel d (α j*Z) (R j)) R Z κ δ A)
    (outer:IvriiOuterFirstBranchInput rho tf R Z δ A):
    let C:=max (ivriiInnerAdapterCoeff A) (ivriiOuterAdapterCoeff A B H)
    0<C ∧ RawScottB4Only rho (fun j=>hydrogenPhysicalModel d (α j*Z) (R j)) R Z ε κ δ C:=by
  dsimp only
  let C:=max (ivriiInnerAdapterCoeff A) (ivriiOuterAdapterCoeff A B H)
  have hC:0<C:=(ivrii_inner_adapter_coeff_pos hA).trans_le (le_max_left _ _)
  have hM:∀ j,Measurable (hydrogenPhysicalModel d (α j*Z) (R j)):=by
    intro j
    unfold hydrogenPhysicalModel
    exact measurable_const.mul (hd.comp (measurable_const.smul (measurable_id.sub_const _)))
  have hi:=ivrii_inner_raw_adapter rho (fun j=>hydrogenPhysicalModel d (α j*Z) (R j)) R hZ hκ hLargeInner hA hRho hM inner
  have ho:=ivrii_outer_raw_complete R α rho tf d ν hZ hε hδ hA hB hH hq hLarge hTailLarge
    hSep hSepCore ha ha1 hTot hRho hTF hScreen hν hEuler tail outer
  refine ⟨hC,⟨?_,?_⟩⟩
  · intro m p hhi hlo
    dsimp only
    have E:=hi m p hlo
    refine ⟨E.1,E.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩
    unfold innerRawError
    positivity
  · intro m p hhi hlo
    dsimp only
    have E:=ho m p hhi hlo
    refine ⟨E.1,E.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)⟩
    unfold outerError outerChoice outerSmall
    positivity

end
end ScottKinetic
#print axioms ScottKinetic.ivrii_raw_both
