import NeutralFrohlichActualLongCenterDerivative

/-! Literal strong/weak derivative profiles in the scalar commutator
pairing: cross radii vanish on disjoint physical balls, and the
remaining exact scaled unit pairings give one factor R_i^-1. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def longCoordinateDerivative (x:ι→PhysSpace) (R:ι→ℝ)
    (g:ι→ι→Fin 3→ℝ) (i j:ι) (l:Fin 3) (y:PhysSpace):ℝ :=
  (if i=j then -scaledShortProfile (R j) (((R j)⁻¹)^3) (fixedLongSpatial l) (x j) y else 0)+
  g i j l*scaledShortProfile (R j) (((R j)⁻¹)^3) fixedRadialLongDerivative (x j) y

def fixedCommutatorScalarConst : ℝ :=
  ∑ l:Fin 3, (|∫ z,fixedRadialH l z*fixedLongSpatial l z|+
    (1/4)*|∫ z,fixedRadialH l z*fixedRadialLongDerivative z|)

lemma fixed_commutator_scalar_const_nonneg :0≤fixedCommutatorScalarConst :=
  Finset.sum_nonneg fun _ _=>by positivity

lemma actual_scaled_H_long_cross_zero (x:ι→PhysSpace) (R:ι→ℝ) (hR:∀ i,0<R i)
    (hdisj:∀ i j,i≠j→Disjoint (Metric.ball (x i) (R i)) (Metric.ball (x j) (R j)))
    (g:ι→ι→Fin 3→ℝ) {i j:ι} (hij:i≠j) (l:Fin 3) (y:PhysSpace):
    scaledShortProfile (R i) (R i)⁻¹ (fixedRadialH l) (x i) y * longCoordinateDerivative x R g i j l y=0 := by
  by_cases hy:y∈Metric.ball (x i) (R i)
  · have hz:y∉Metric.ball (x j) (R j):=fun h=>Set.disjoint_left.mp (hdisj i j hij) hy h
    unfold longCoordinateDerivative
    rw [if_neg hij,actual_scaled_profile_support _ _ (hR j) _ fixed_long_derivative_support _ y hz,mul_zero,add_zero,mul_zero]
  · unfold fixedRadialH
    rw [actual_scaled_profile_support _ _ (hR i) _ (unit_radial_H_exterior_zero _
      actual_unit_cutoff_properties.2.2.1 l) _ y hy,zero_mul]

lemma physical_sq_integrable_product {f k:PhysSpace→ℝ}
    (hf:Measurable f) (hk:Measurable k)
    (h1:Integrable (fun y=>‖f y‖^2) volume) (h2:Integrable (fun y=>‖k y‖^2) volume):
    Integrable (fun y=>f y*k y) volume := by
  apply ((h1.add h2).div_const 2).mono' (hf.mul hk).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,sq_abs]
  nlinarith only [sq_nonneg (|f y|-|k y|),sq_abs (f y),sq_abs (k y)]

theorem actual_scalar_long_pairing_bound (x:ι→PhysSpace) (R:ι→ℝ) (hR:∀ i,0<R i)
    (hdisj:∀ i j,i≠j→Disjoint (Metric.ball (x i) (R i)) (Metric.ball (x j) (R j)))
    (g:ι→ι→Fin 3→ℝ) (hg:∀ i l,|g i i l|≤1/4):
    let H (i:ι)(l:Fin 3):=scaledShortProfile (R i) (R i)⁻¹ (fixedRadialH l) (x i)
    (∀ i l,Integrable (fun y=> H i l y*(∑ j,longCoordinateDerivative x R g i j l y)) volume) ∧
    |∑ i,∑ l:Fin 3,∫ y,H i l y*(∑ j,longCoordinateDerivative x R g i j l y)|≤
      fixedCommutatorScalarConst*(∑ i,(R i)⁻¹) := by
  dsimp only
  let H(i:ι)(l:Fin 3):=scaledShortProfile (R i) (R i)⁻¹ (fixedRadialH l) (x i)
  let G(i:ι)(l:Fin 3):=scaledShortProfile (R i) (((R i)⁻¹)^3) (fixedLongSpatial l) (x i)
  let D(i:ι):=scaledShortProfile (R i) (((R i)⁻¹)^3) fixedRadialLongDerivative (x i)
  obtain ⟨hχ,_,hright,hχb,_,_⟩:=actual_unit_cutoff_properties
  have hHi(i:ι)(l:Fin 3):Integrable (fun y=>‖H i l y‖^2) volume:=
    actual_scaled_profile_sq_integrable _ _ (hR i) _ (unit_radial_H_sq_integrable _ hχ hright hχb l) _
  have hHm(i:ι)(l:Fin 3):Measurable (H i l):=scaled_profile_measurable _ _ (unit_radial_H_measurable _ hχ l) _
  have hG(i:ι)(l:Fin 3):Integrable (fun y=>H i l y*G i l y) volume:=
    physical_sq_integrable_product (hHm i l) (scaled_profile_measurable _ _ (fixed_long_spatial_measurable l) _)
      (hHi i l) (actual_fixed_long_spatial_trace _ (hR i) _ l).1
  have hD(i:ι)(l:Fin 3):Integrable (fun y=>H i l y*D i y) volume:=
    physical_sq_integrable_product (hHm i l) (scaled_profile_measurable _ _ fixed_long_derivative_measurable _)
      (hHi i l) (actual_fixed_long_radius_trace _ (hR i) _).1
  have hEq(i:ι)(l:Fin 3)(y:PhysSpace):H i l y*(∑ j,longCoordinateDerivative x R g i j l y)=
      -(H i l y*G i l y)+g i i l*(H i l y*D i y) := by
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · unfold longCoordinateDerivative
      rw [if_pos rfl]
      change H i l y*(-G i l y+g i i l*D i y)=_
      ring
    · intro j _ hj
      exact actual_scaled_H_long_cross_zero x R hR hdisj g (Ne.symm hj) l y
    · simp
  have hInt(i:ι)(l:Fin 3):Integrable (fun y=>H i l y*(∑ j,longCoordinateDerivative x R g i j l y)) volume := by
    simp_rw [hEq]
    exact (hG i l).neg.add ((hD i l).const_mul _)
  refine ⟨hInt,?_⟩
  have hScale(i:ι)(f k:PhysSpace→ℝ):
      (∫ y,scaledShortProfile (R i) (R i)⁻¹ f (x i) y*
        scaledShortProfile (R i) (((R i)⁻¹)^3) k (x i) y) =
        (R i)⁻¹*(∫ y,f y*k y):=by
    rw [actual_scaled_profile_pair_integral _ _ _ (hR i)]
    have he:(R i)⁻¹*(R i)⁻¹^3*R i^3=(R i)⁻¹:=by field_simp [(hR i).ne']
    rw [he]
  have hpair(i:ι)(l:Fin 3):
      |∫ y,H i l y*(∑ j,longCoordinateDerivative x R g i j l y)|≤
        (R i)⁻¹*(|∫ z,fixedRadialH l z*fixedLongSpatial l z|+
          (1/4)*|∫ z,fixedRadialH l z*fixedRadialLongDerivative z|):=by
    simp_rw [hEq]
    have hgneg : Integrable (fun y=> -(H i l y*G i l y)) volume:=(hG i l).neg
    have hdconst : Integrable (fun y=>g i i l*(H i l y*D i y)) volume:=(hD i l).const_mul _
    rw [integral_add hgneg hdconst,integral_neg,integral_const_mul]
    unfold H G D
    rw [hScale,hScale]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr (hR i).le)]
    have h:=mul_le_mul_of_nonneg_right (hg i l) (abs_nonneg (∫ z,fixedRadialH l z*fixedRadialLongDerivative z))
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hR i).le)
    nlinarith only [h']
  change |∑ i,∑ l:Fin 3,∫ y,H i l y*(∑ j,longCoordinateDerivative x R g i j l y)|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum(i:ι):|∑ l:Fin 3,∫ y,H i l y*(∑ j,longCoordinateDerivative x R g i j l y)|≤
      (R i)⁻¹*fixedCommutatorScalarConst:=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold fixedCommutatorScalarConst
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _=>hpair i l
  calc
    _≤∑ i,(R i)⁻¹*fixedCommutatorScalarConst:=Finset.sum_le_sum fun i _=>hsum i
    _=fixedCommutatorScalarConst*(∑ i,(R i)⁻¹):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_scaled_H_long_cross_zero
#print axioms NeutralFrohlichGram.actual_scalar_long_pairing_bound
