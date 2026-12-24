import CriticalRange.LiteralCriticalUnitCubeTiling
import CriticalRange.LiteralCriticalAffineFamilyMassLaw

/-! Actual unit-cube mass has the law of the lattice average of
translated unit-cube masses. Not a conclusion from the equal marginal
laws: first push the genuinely joint family scaling through summation;
then use saturated geometric subadditivity to replace the mesh sum by
the true unit-cube range mass. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

/-- The physical mesh cells are an affine rescaling of the translated
unscaled unit cubes, simultaneously. -/
theorem literal_critical_grid_cell_eq_rescaled_translate {N n : ℕ}
    (j : Fin N → Fin n) (a : ℝ) :
    literalAffineParameterCell a (a • literalCriticalLatticeOrigin j) (literalCriticalUnitCube N) =
      literalAffineParameterCell a 0
        (literalAffineParameterCell 1 (literalCriticalLatticeOrigin j) (literalCriticalUnitCube N)) := by
  simp only [literalAffineParameterCell,image_image,Function.comp_def,zero_add,one_smul,smul_add]

/-- For each strictly positive mesh denominator n, the actual
unit-cube range mass has the law of the lattice average. The explicit
HLY upper cover input is used for the verified a.e. unit-cube mesh
additivity, not imposed as a joint-law premise. -/
theorem literal_critical_unit_cube_mass_eq_grid_average_in_law
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (hH : 0<H)
    (hcrit : H*(d:ℝ)=(N:ℝ))
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N))
    (n : ℕ) (hn : 0<n) :
    P.map (literalCriticalMassOnParameterSet x (literalCriticalUnitCube N)) =
      P.map (fun ω => ENNReal.ofReal (((n:ℝ)⁻¹)^N) *
        ∑ j : Fin N → Fin n, literalCriticalMassOnParameterSet x
          (literalAffineParameterCell 1 (literalCriticalLatticeOrigin j)
            (literalCriticalUnitCube N)) ω) := by
  let I := Fin N → Fin n
  let a : ℝ := (n:ℝ)⁻¹
  have ha : 0<a := inv_pos.mpr (Nat.cast_pos.mpr hn)
  let J := literalCriticalUnitCube N
  have hJ : IsCompact J := isCompact_literalCriticalUnitCube N
  let U (j : I) := literalAffineParameterCell 1 (literalCriticalLatticeOrigin j) J
  let K (j : I) := literalAffineParameterCell a (a • literalCriticalLatticeOrigin j) J
  have hU (j : I) : IsCompact (U j) :=
    hJ.image (continuous_const.add (continuous_id.const_smul (1:ℝ)))
  have hK (j : I) : IsCompact (K j) :=
    hJ.image (continuous_const.add (continuous_id.const_smul a))
  let F := literalCriticalFamilyRangeMass x K
  let W := literalCriticalFamilyRangeMass x U
  let c := ENNReal.ofReal (a^N)
  let G (ω : Ω) (j : I) : ℝ≥0∞ := c*W ω j
  have hf (j : I) : AEMeasurable (fun ω => F ω j) P :=
    aemeasurable_literal_compact_range_mass hd P x hx (K j) (hK j) hcx
  have hw (j : I) : AEMeasurable (fun ω => W ω j) P :=
    aemeasurable_literal_compact_range_mass hd P x hx (U j) (hU j) hcx
  have hF : AEMeasurable F P := aemeasurable_pi_lambda F hf
  have hG : AEMeasurable G P := aemeasurable_pi_lambda G (fun j => aemeasurable_const.mul (hw j))
  have hLaw : P.map F = P.map G := by
    have hAff (j : I) : (fun t : ParameterEuclidean N => 0+a • t) '' U j = K j :=
      (literal_critical_grid_cell_eq_rescaled_translate j a).symm
    have hFun : (fun j : I => (fun t : ParameterEuclidean N => 0+a • t) '' U j) = K :=
      funext hAff
    have h := literal_critical_affine_family_mass_joint_law hd P x hx hcx H a hH ha hcrit
      law 0 U hU
    rw [hFun] at h
    exact h
  let S (v : I → ℝ≥0∞) : ℝ≥0∞ := ∑ j, v j
  have hS : Measurable S := Finset.measurable_sum Finset.univ
    (fun j _ => measurable_pi_apply j)
  have hM : literalCriticalMassOnParameterSet x J =ᵐ[P] S ∘ F :=
    literal_critical_unit_cube_grid_mass_ae_sum hd P x hx hcx H law hH hcrit hUpper n hn
  calc
    _ = P.map (S ∘ F) := Measure.map_congr hM
    _ = (P.map F).map S := (AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hF).symm
    _ = (P.map G).map S := congrArg (fun q : Measure (I → ℝ≥0∞) => q.map S) hLaw
    _ = P.map (S ∘ G) := AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hG
    _ = _ := by
      apply Measure.map_congr
      exact Filter.Eventually.of_forall fun ω => (Finset.mul_sum _ _ _).symm

end
end CriticalRange
