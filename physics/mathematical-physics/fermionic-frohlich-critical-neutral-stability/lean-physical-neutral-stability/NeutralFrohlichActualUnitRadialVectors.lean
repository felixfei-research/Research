import NeutralFrohlichActualUnitRadialMass

/-! Literal unit vector components and the radius derivative components
used by the physical short-field frame. No independent abstract
L² or support inputs on these profiles are needed. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology RealInnerProductSpace
namespace NeutralFrohlichGram

def unitRadialH (χ : ℝ→ℝ) (l : Fin 3) (x : PhysSpace) : ℝ :=
  coulombPrefactor*χ (‖x‖^2)*⟪physBasis l,x⟫*(‖x‖^2)⁻¹

def unitRadialD (χ : ℝ→ℝ) (l : Fin 3) (x : PhysSpace) : ℝ :=
  -2*coulombPrefactor*deriv χ (‖x‖^2)*⟪physBasis l,x⟫

theorem unit_radial_H_measurable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) (l:Fin 3) :
    Measurable (unitRadialH χ l) := by
  have hc := (hχ.continuous.comp (continuous_norm.pow 2)).measurable (α:=PhysSpace)
  have hi : Measurable (fun x:PhysSpace=>⟪physBasis l,x⟫) := (innerSL ℝ (physBasis l)).continuous.measurable
  unfold unitRadialH
  exact ((hc.const_mul _).mul hi).mul (by fun_prop)

theorem unit_radial_D_measurable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) (l:Fin 3) :
    Measurable (unitRadialD χ l) := by
  have hc := ((hχ.continuous_deriv le_rfl).comp (continuous_norm.pow 2)).measurable (α:=PhysSpace)
  have hi : Measurable (fun x:PhysSpace=>⟪physBasis l,x⟫) := (innerSL ℝ (physBasis l)).continuous.measurable
  unfold unitRadialD
  exact (hc.const_mul _).mul hi

theorem unit_radial_H_exterior_zero (χ : ℝ→ℝ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (l:Fin 3) (x:PhysSpace) (hx:1≤‖x‖) :
    unitRadialH χ l x=0 := by
  have ht : (1/4:ℝ)<‖x‖^2 := by nlinarith only [hx,sq_nonneg (‖x‖-1)]
  simp [unitRadialH,hcut _ ht]

theorem unit_radial_D_exterior_zero (χ : ℝ→ℝ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (l:Fin 3) (x:PhysSpace) (hx:1≤‖x‖) :
    unitRadialD χ l x=0 := by
  have ht : (1/4:ℝ)<‖x‖^2 := by nlinarith only [hx,sq_nonneg (‖x‖-1)]
  simp [unitRadialD,cutoff_deriv_zero_on_open_tail χ (1/4) 0 hcut ht]

lemma physBasis_inner_abs (l:Fin 3) (x:PhysSpace) : |⟪physBasis l,x⟫|≤‖x‖ := by
  have h := abs_real_inner_le_norm (physBasis l) x
  rwa [physBasis.orthonormal.norm_eq_one l,one_mul] at h

lemma unit_radial_H_sq_bound (χ : ℝ→ℝ) (hχb:∀ t,|χ t|≤1) (l:Fin 3) (x:PhysSpace) :
    ‖unitRadialH χ l x‖^2≤coulombPrefactor^2*(‖x‖^2)⁻¹ := by
  have hc : 0≤coulombPrefactor := by unfold coulombPrefactor;positivity
  have hI : 0≤(‖x‖^2)⁻¹ := by positivity
  have hab : |unitRadialH χ l x|≤coulombPrefactor*‖x‖*(‖x‖^2)⁻¹ := by
    unfold unitRadialH
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hI]
    have hb' : |χ (‖x‖^2)| * |⟪physBasis l,x⟫| ≤ ‖x‖ :=
      (mul_le_of_le_one_left (abs_nonneg _) (hχb _)).trans (physBasis_inner_abs l x)
    calc
      coulombPrefactor*|χ (‖x‖^2)| * |⟪physBasis l,x⟫| * (‖x‖^2)⁻¹ =
          (coulombPrefactor*(|χ (‖x‖^2)| * |⟪physBasis l,x⟫|))*(‖x‖^2)⁻¹ := by ring
      _ ≤ coulombPrefactor*‖x‖*(‖x‖^2)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hc) hI
  rw [Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans_eq ?_
  by_cases hx:‖x‖=0
  · simp [hx]
  · field_simp [hx]

theorem unit_radial_H_sq_integrable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (hχb:∀ t,|χ t|≤1) (l:Fin 3) :
    Integrable (fun x=>‖unitRadialH χ l x‖^2) volume := by
  have hI := (physical_radial_core_integrable 1 (by norm_num)).const_mul (coulombPrefactor^2)
  apply hI.mono' ((unit_radial_H_measurable χ hχ l).norm.pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  by_cases hx:‖x‖≤1
  · rw [indicator_of_mem (show ‖x‖∈Iic (1:ℝ) from hx)]
    exact unit_radial_H_sq_bound χ hχb l x
  · rw [unit_radial_H_exterior_zero χ hcut l x (le_of_lt (lt_of_not_ge hx)),norm_zero,zero_pow (by decide : 2≠0)]
    rw [indicator_of_notMem (show ‖x‖∉Iic (1:ℝ) from hx),mul_zero]

theorem unit_radial_D_sq_integrable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (D:ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D) (l:Fin 3) :
    Integrable (fun x=>‖unitRadialD χ l x‖^2) volume := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  let C:=2*coulombPrefactor*D
  have hc : 0≤coulombPrefactor := by unfold coulombPrefactor;positivity
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hI : IntegrableOn (fun _ : PhysSpace=>C^2) K volume :=
    integrableOn_const ((IsCompact.measure_lt_top (μ:=volume) (isCompact_closedBall (0:PhysSpace) 1)).ne)
  apply ((integrable_indicator_iff hK).2 hI).mono' ((unit_radial_D_measurable χ hχ l).norm.pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  by_cases hx:x∈K
  · rw [indicator_of_mem hx]
    have hh:‖x‖≤1:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using hx
    rw [Real.norm_eq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold unitRadialD C
    rw [abs_mul,abs_mul,abs_of_nonpos (by linarith : -2*coulombPrefactor≤0)]
    have h1:|⟪physBasis l,x⟫|≤1:=(physBasis_inner_abs l x).trans hh
    calc
      -(-2*coulombPrefactor)*|deriv χ (‖x‖^2)| *|⟪physBasis l,x⟫|
           ≤ (2*coulombPrefactor*D)*1 := mul_le_mul
                (by linarith only [mul_le_mul_of_nonneg_left (hDb (‖x‖^2)) (show 0≤2*coulombPrefactor by positivity)])
                h1 (abs_nonneg _) (by positivity)
      _ = 2*coulombPrefactor*D := by ring
  · have hh:1≤‖x‖ := le_of_lt (lt_of_not_ge (show ¬‖x‖≤1 from fun hy=>hx (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hy)))
    rw [indicator_of_notMem hx,unit_radial_D_exterior_zero χ hcut l x hh,norm_zero,zero_pow (by decide : 2≠0)]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.unit_radial_H_sq_bound
#print axioms NeutralFrohlichGram.unit_radial_H_sq_integrable
#print axioms NeutralFrohlichGram.unit_radial_D_sq_integrable
#print axioms NeutralFrohlichGram.unit_radial_H_exterior_zero
#print axioms NeutralFrohlichGram.unit_radial_D_exterior_zero
#print axioms NeutralFrohlichGram.unit_radial_H_measurable
#print axioms NeutralFrohlichGram.unit_radial_D_measurable
