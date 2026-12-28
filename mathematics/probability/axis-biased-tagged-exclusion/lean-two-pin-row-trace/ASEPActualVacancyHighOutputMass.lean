import ASEPActualVacancyPinSliceMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualHighDegreeOutput (n:ℕ) (r:ℝ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):Finset Site→ℂ:=
  if hn:0<n then (fun B=>f B-actualPhysicalBallProjection n hn r f hf B) else 0

theorem actualHighDegreeOutput_l2 (n:ℕ) (r:ℝ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    Summable fun B=>‖actualHighDegreeOutput n r f hf B‖^2:=by
  unfold actualHighDegreeOutput
  split_ifs with h
  · exact actualL2_sub _ _ hf (actualPhysicalBallL2 n h r f hf)
  · simpa using (summable_zero:Summable (0:Finset Site→ℝ))

theorem actualHighDegreeOutput_mass (n:ℕ) (r:ℝ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    homogeneousSqMass n (actualHighDegreeOutput n r f hf)≤4*homogeneousSqMass n f:=by
  unfold actualHighDegreeOutput
  split_ifs with h
  · apply (homogeneousSqMass_sub n f _).trans
    apply (mul_le_mul_left' (add_le_add_left (actualPhysicalBallMassContraction n h r f hf) _) 2).trans
    ring_nf
    exact le_rfl
  · have H:homogeneousSqMass n (0:Finset Site→ℂ)=0:=by unfold homogeneousSqMass;simp
    rw [H];exact zero_le _

theorem actualHighTaggedOutputMass (j:TaggedShiftKind) (n:ℕ) (r:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualHighDegreeOutput n r (actualTaggedDifference j g) (actualTaggedDifference_l2 j g hg))≤
      16*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  apply (actualHighDegreeOutput_mass _ _ _ _).trans
  apply (mul_le_mul_left' (actualTaggedDifferenceEnergy j n g) 4).trans
  ring_nf
  exact le_rfl

#print axioms actualHighDegreeOutput_mass
#print axioms actualHighTaggedOutputMass
end
end ASEPTwoPin
