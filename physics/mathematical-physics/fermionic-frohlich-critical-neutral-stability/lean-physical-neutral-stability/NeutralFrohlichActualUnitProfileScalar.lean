import NeutralFrohlichActualPhysicalScalarCancellation

/-! Complete exact scalar cancellation and local remainder for
the actual scaled fields from a unit Coulomb split. Measurable
integrable unit s and bounded L² unit L suffice; no independent
mixed product or pair integral premises. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem actual_physical_coulomb_field_scale (R : ℝ) (hR:0<R) (x y : PhysSpace) :
    physicalCoulombField x y =
      scaledShortProfile R ((R⁻¹)^2) (physicalCoulombField 0) x y := by
  unfold scaledShortProfile physicalCoulombField
  rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  by_cases h:y=x
  · simp [h]
  · have hn : ‖y-x‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hp : Real.sqrt Real.pi≠0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hR.ne',hn,Real.pi_ne_zero,hp]

theorem actual_scaled_scalar_mixed_integrability (x : ι→PhysSpace) (R : ι→ℝ) (hR:∀ i,0<R i)
    (L s : PhysSpace→ℝ) (hLm:Measurable L) (hsm:Measurable s)
    (hL2:Integrable (fun y=>‖L y‖^2) volume) (hs1:Integrable s volume)
    (C : ℝ) (hC:0≤C) (hLC:∀ y,|L y|≤C) :
    let ell (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) L (x i)
    let shr (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) s (x i)
    (∀ i j, Integrable (fun y=>ell i y*ell j y) volume) ∧
    (∀ i j, Integrable (fun y=>shr i y*ell j y) volume) := by
  dsimp only
  let ell (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) L (x i)
  let shr (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) s (x i)
  have hmE (i : ι) : Measurable (ell i) := by unfold ell scaledShortProfile; exact (hLm.comp (by fun_prop)).const_mul _
  have hmS (i : ι) : Measurable (shr i) := by unfold shr scaledShortProfile; exact (hsm.comp (by fun_prop)).const_mul _
  have hIE (i : ι) : Integrable (fun y=>‖ell i y‖^2) volume :=
    actual_scaled_profile_sq_integrable _ _ (hR i) L hL2 (x i)
  have hIS (i : ι) : Integrable (shr i) volume :=
    (translated_physical_scale_integrable _ (hR i) s hs1 (x i)).const_mul _
  have hEc (i : ι) (y : PhysSpace) : |ell i y|≤((R i)⁻¹)^2*C := by
    unfold ell scaledShortProfile
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hLC _) (sq_nonneg _)
  constructor
  · intro i j
    have hG := ((hIE i).add (hIE j)).div_const 2
    apply hG.mono' ((hmE i).mul (hmE j)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,sq_abs]
    nlinarith only [sq_nonneg (|ell i y|-|ell j y|),sq_abs (ell i y),sq_abs (ell j y)]
  · intro i j
    have hG := (hIS i).norm.const_mul (((R j)⁻¹)^2*C)
    apply hG.mono' ((hmS i).mul (hmE j)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    simp only [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hEc j y) (abs_nonneg _)).trans_eq (by ring)

theorem actual_unit_profile_scalar_neutral_bound (x : ι→PhysSpace) (hx:Function.Injective x)
    (c0 α : ℝ) (hc0:0<c0) (hα:0<α)
    (L s : PhysSpace→ℝ) (hLm:Measurable L) (hsm:Measurable s)
    (hL2:Integrable (fun y=>‖L y‖^2) volume) (hs1:Integrable s volume)
    (C : ℝ) (hC:0≤C) (hLC:∀ y,|L y|≤C)
    (hsup : ∀ y,1≤‖y‖→s y=0)
    (hSplit : ∀ y,physicalCoulombField 0 y=L y+s y) :
    let R (i : ι):=localRadius c0 α (nearestSeparation x i)
    let ell (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) L (x i)
    let shr (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) s (x i)
    |α*(∑ i,∑ j ∈ Finset.univ.erase i,(dist (x i) (x j))⁻¹)-α*fieldScalar ell shr| ≤
      α * |(∫ y,(L y)^2)+2*(∫ y,s y*L y)| * frameRadiusCost x c0 α := by
  dsimp only
  let R (i : ι):=localRadius c0 α (nearestSeparation x i)
  let ell (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) L (x i)
  let shr (i : ι):=scaledShortProfile (R i) (((R i)⁻¹)^2) s (x i)
  have hR (i : ι) : 0<R i:=actual_short_frame_radius_pos x hx c0 α hc0 hα i
  obtain ⟨hLL,hSL⟩ := actual_scaled_scalar_mixed_integrability x R hR L s hLm hsm hL2 hs1 C hC hLC
  have hv (i : ι) (y : PhysSpace) : physicalCoulombField (x i) y=ell i y+shr i y := by
    rw [actual_physical_coulomb_field_scale (R i) (hR i)]
    unfold ell shr scaledShortProfile
    rw [hSplit]
    ring
  have hs (i j : ι) (hij:i≠j) (y : PhysSpace) : shr i y*shr j y=0 := by
    by_cases hi:y∈Metric.ball (x i) (R i)
    · have hj : y∉Metric.ball (x j) (R j) := fun hj=>
        Set.disjoint_left.mp (actual_moving_balls_pairwise_disjoint x c0 α hij) hi hj
      rw [show shr j y=0 from actual_scaled_profile_support _ _ (hR j) s hsup _ _ hj,mul_zero]
    · rw [show shr i y=0 from actual_scaled_profile_support _ _ (hR i) s hsup _ _ hi,zero_mul]
  change |α*(∑ i,∑ j ∈ Finset.univ.erase i,(dist (x i) (x j))⁻¹)-α*fieldScalar ell shr| ≤_
  rw [actual_physical_scalar_cancellation x hx ell shr hLL hSL hv hs α,neg_mul,abs_neg]
  exact actual_scaled_scalar_remainder_bound x R hR L s α hα.le

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_physical_coulomb_field_scale
#print axioms NeutralFrohlichGram.actual_scaled_scalar_mixed_integrability
#print axioms NeutralFrohlichGram.actual_unit_profile_scalar_neutral_bound
