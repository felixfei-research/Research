import ASEPActualConveyorCommutatorFormula
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualConveyorCommutatorFixedDegreeStrong (n:ℕ) (hn:0<n) (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i))
    (hb:∀i z,0≤p i z∧p i z≤1) (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1))
    (rev:Bool) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let D:=actualOrientedConveyorDifference rev
    let V:=D g
    let hV:=actualOrientedConveyorDifference_l2 rev g hg
    Tendsto (fun i=>homogeneousSqMass n (fun B=>D (actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg) B-
      actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) V hV B)) atTop (𝓝 0):=by
  intro D V hV
  let F:=fun i=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg
  let G:=fun i=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) V hV
  let M:=fun i=>homogeneousSqMass n (fun B=>F i B-g B)
  let N:=fun i=>homogeneousSqMass n (fun B=>G i B-V B)
  have hM:Tendsto M atTop (𝓝 0):=actualPhysicalBoundedMultiplierStrongMass n hn p hp hb hlim g hg
  have hN:Tendsto N atTop (𝓝 0):=actualPhysicalBoundedMultiplierStrongMass n hn p hp hb hlim V hV
  have ht:Tendsto (fun i=>2*(4*M i+N i)) atTop (𝓝 0):=by
    have hm:Tendsto (fun i=>4*M i) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul (a:=4) (b:=0) tendsto_const_nhds (Or.inr (by simp)) hM (Or.inr (by finiteness))
    have hh:=hm.add hN
    simpa only [add_zero,mul_zero] using ENNReal.Tendsto.mul (a:=2) (b:=0) tendsto_const_nhds (Or.inr (by simp)) (by simpa only [add_zero] using hh) (Or.inr (by finiteness))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>zero_le _)
  intro i
  change homogeneousSqMass n (fun B=>D (F i) B-G i B)≤2*(4*M i+N i)
  have he:(fun B=>D (F i) B-G i B)=(fun B=>D (fun X=>F i X-g X) B-(G i B-V B)):=by
    unfold D
    rw [actualOrientedConveyorDifference_sub]
    funext B;unfold V D;ring
  rw [he]
  apply (homogeneousSqMass_sub n _ _).trans
  exact mul_le_mul_left' (add_le_add_right (actualOrientedConveyorDifferenceBound rev n (fun B=>F i B-g B)) _) _

#print axioms actualConveyorCommutatorFixedDegreeStrong
end
end ASEPTwoPin
