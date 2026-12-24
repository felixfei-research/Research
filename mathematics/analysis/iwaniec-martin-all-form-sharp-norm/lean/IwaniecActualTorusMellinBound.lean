import IwaniecActualEnvelopeIntegral
import IwaniecActualMellinIdentity
import IwaniecActualBurkholderMajorization
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual signed Mellin Fubini step and (3.5)–(3.7), for bounded
Hilbert-valued fields satisfying the section-2 contact/angle and
div–curl pairings. Joint measurability is explicit. -/
noncomputable section
open MeasureTheory Set
open scoped Interval RealInnerProductSpace
namespace IwaniecMartin
variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Q]

theorem literal_mellin_intervalIntegrable (p : ℝ) (hp : 2<p) (X Y : E) :
    IntervalIntegrable (fun R=>mellinKernel p R X Y) volume 0 (u X Y) := by
  have hU := u_nonneg X Y
  have i1 : IntervalIntegrable (fun R : ℝ => R^(p-2)) volume 0 (u X Y) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun R : ℝ => R^(p-1)) volume 0 (u X Y) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i3 : IntervalIntegrable (fun R : ℝ => R^(p-3)) volume 0 (u X Y) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  apply ((i1.const_mul (s X Y)).sub i2 |>.sub (i3.const_mul (D X Y))).congr
  intro R hR
  rw [uIoc_of_le hU] at hR
  exact (mellin_kernel_on_support p R X Y hR.1 hR.2).symm

theorem literal_mellin_on_cap (p M : ℝ) (hp : 2<p) (X Y : E) (hM : u X Y ≤ M) :
    (∫ R in (0:ℝ)..M, mellinKernel p R X Y) =
      (u X Y)^(p-1)*((p-1)*t X Y-s X Y)/(p*(p-1)*(p-2)) := by
  have hTail : IntervalIntegrable (fun R=>mellinKernel p R X Y) volume (u X Y) M := by
    apply (intervalIntegrable_const (c := (0:ℝ))).congr
    intro R hR
    rw [uIoc_of_le hM] at hR
    exact (mellin_kernel_zero_tail p R X Y hR.1.le).symm
  have hZ : (∫ R in u X Y..M, mellinKernel p R X Y)=0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with R hR
    rw [uIoc_of_le hM] at hR
    exact mellin_kernel_zero_tail p R X Y hR.1.le
  have hA := intervalIntegral.integral_add_adjacent_intervals (literal_mellin_intervalIntegrable p hp X Y) hTail
  rw [hZ, add_zero] at hA
  rw [←hA, literal_mellin_identity p hp]

theorem norm_Y_le_u (X Y : E) : ‖Y‖ ≤ u X Y := by
  have h := norm_sub_le (X+Y) (X-Y)
  have he : X+Y-(X-Y)=(2:ℝ) • Y := by module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  unfold u s t
  linarith

theorem literal_mellin_joint_integrable (μ : Measure Q) [IsProbabilityMeasure μ]
    (p M : ℝ) (hp : 2<p) (hM : 0≤M)
    (X Y : Q→E) (hCap : ∀ q,u (X q) (Y q) ≤ M)
    (hMeas : AEStronglyMeasurable (fun z : ℝ×Q => mellinKernel p z.1 (X z.2) (Y z.2))
      ((volume.restrict (Ioc 0 M)).prod μ)) :
    Integrable (fun z : ℝ×Q => mellinKernel p z.1 (X z.2) (Y z.2)) ((volume.restrict (Ioc 0 M)).prod μ) := by
  have i : IntervalIntegrable (fun R : ℝ => R^(p-3)) volume 0 M :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i' : Integrable (fun R : ℝ => R^(p-3)) (volume.restrict (Ioc 0 M)) := i.1
  have hi : Integrable (fun R : ℝ=> (4*M^2)*R^(p-3)) (volume.restrict (Ioc 0 M)) := i'.const_mul _
  have hi' := hi.comp_fst μ
  apply hi'.mono' hMeas
  have hMem : ∀ᵐ z ∂((volume.restrict (Ioc 0 M)).prod μ), z.1∈Ioc (0:ℝ) M := by
    have h := ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=M))
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr
    exact h.mono (fun R hR => Filter.Eventually.of_forall (fun (_:Q)=>hR))
  filter_upwards [hMem] with z hz
  let A := X z.2
  let B := Y z.2
  have hU := hCap z.2
  have hA : ‖A‖≤M := le_trans (norm_bounds A B).2 hU
  have hB : ‖B‖≤M := le_trans (norm_Y_le_u A B) hU
  have hD : |D A B|≤M^2 := by
    unfold D
    have hb := abs_real_inner_le_norm A B
    exact hb.trans (by nlinarith only [mul_le_mul hA hB (norm_nonneg B) hM])
  have hS : s A B ≤ 2*M := by
    unfold s; linarith only [norm_add_le A B,hA,hB]
  have hF : |F z.1 A B - D A B| ≤ 4*M^2 := by
    unfold F
    have hs0 : 0≤s A B := norm_nonneg _
    have hRs : 0≤z.1*s A B := mul_nonneg hz.1.le hs0
    have hR2 : 0≤z.1^2 := sq_nonneg _
    have h1 : z.1*s A B ≤ 2*M^2 := by nlinarith only [mul_le_mul hz.2 hS hs0 hM]
    have h2 : z.1^2≤M^2 := (sq_le_sq₀ hz.1.le hM).mpr hz.2
    have hh := abs_sub (z.1*s A B-z.1^2) (D A B)
    have hh' := abs_sub (z.1*s A B) (z.1^2)
    rw [abs_of_nonneg hRs,abs_of_nonneg hR2] at hh'
    linarith
  have hLD : |L z.1 A B-D A B|≤4*M^2 := by
    unfold L
    split_ifs
    · simp; positivity
    · exact hF
  change ‖mellinKernel p z.1 A B‖ ≤ _
  rw [Real.norm_eq_abs,mellinKernel,abs_mul,abs_of_nonneg (Real.rpow_nonneg hz.1.le _)]
  exact (mul_le_mul_of_nonneg_left hLD (Real.rpow_nonneg hz.1.le _)).trans_eq (by ring)

theorem literal_mellin_burkholder_integral (μ : Measure Q) [IsProbabilityMeasure μ]
    (p M : ℝ) (hp : 2<p) (hM : 0≤M) (X Y : Q→E)
    (hCap : ∀ q,u (X q) (Y q)≤M)
    (hD : Integrable (fun q=>D (X q) (Y q)) μ) (hD0 : (∫ q,D (X q) (Y q) ∂μ)=0)
    (hL : ∀ R,0<R→Integrable (fun q=>L R (X q) (Y q)) μ)
    (hEq : ∀ R,0<R→0≤∫ q,L R (X q) (Y q) ∂μ)
    (hMeas : AEStronglyMeasurable (fun z : ℝ×Q => mellinKernel p z.1 (X z.2) (Y z.2))
      ((volume.restrict (Ioc 0 M)).prod μ)) :
    0 ≤ ∫ q, ((p-1)*t (X q) (Y q)-s (X q) (Y q))*(s (X q) (Y q)+t (X q) (Y q))^(p-1) ∂μ := by
  have hJ := literal_mellin_joint_integrable μ p M hp hM X Y hCap hMeas
  have hJ' : Integrable (Function.uncurry fun R q=>mellinKernel p R (X q) (Y q))
      ((volume.restrict (uIoc 0 M)).prod μ) := by rwa [uIoc_of_le hM]
  have hFub := intervalIntegral_integral_swap hJ'
  have hPosR : ∀ R∈Ioc (0:ℝ) M, 0≤∫ q,mellinKernel p R (X q) (Y q) ∂μ := by
    intro R hR
    unfold mellinKernel
    rw [integral_const_mul, integral_sub (hL R hR.1) hD,hD0,sub_zero]
    exact mul_nonneg (Real.rpow_nonneg hR.1.le _) (hEq R hR.1)
  have hPos : 0≤∫ R in (0:ℝ)..M, ∫ q,mellinKernel p R (X q) (Y q) ∂μ := by
    rw [intervalIntegral.integral_of_le hM]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono hPosR)
  rw [hFub] at hPos
  let C := (2:ℝ)^(p-1)*p*(p-1)*(p-2)
  have hC : 0<C := by
    dsimp [C]
    exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)) (by linarith)) (by linarith)
  have hcong (q : Q) :
      ((p-1)*t (X q) (Y q)-s (X q) (Y q))*(s (X q) (Y q)+t (X q) (Y q))^(p-1) =
      C*(∫ R in (0:ℝ)..M, mellinKernel p R (X q) (Y q)) := by
    rw [literal_mellin_on_cap p M hp _ _ (hCap q)]
    dsimp [C]
    have hu : 0≤u (X q) (Y q) := u_nonneg _ _
    have he : s (X q) (Y q)+t (X q) (Y q) = 2*u (X q) (Y q) := by unfold u; ring
    rw [he,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hu]
    field_simp [show p≠0 by linarith,show p-1≠0 by linarith,show p-2≠0 by linarith]
  simp_rw [hcong]
  rw [integral_const_mul]
  exact mul_nonneg hC.le hPos

theorem literal_torus_power_inequality (μ : Measure Q)
    (p : ℝ) (hp : 2<p) (X Y : Q→E)
    (hBurk : 0≤∫ q,((p-1)*t (X q) (Y q)-s (X q) (Y q))*
      (s (X q) (Y q)+t (X q) (Y q))^(p-1) ∂μ)
    (hS : Integrable (fun q=>(s (X q) (Y q))^p) μ)
    (hT : Integrable (fun q=>(t (X q) (Y q))^p) μ)
    (hB : Integrable (fun q=>((p-1)*t (X q) (Y q)-s (X q) (Y q))*
      (s (X q) (Y q)+t (X q) (Y q))^(p-1)) μ) :
    (∫ q,(s (X q) (Y q))^p ∂μ) ≤ (p-1)^p*(∫ q,(t (X q) (Y q))^p ∂μ) := by
  let A := fun q=> (s (X q) (Y q))^p-(p-1)^p*(t (X q) (Y q))^p
  let B := fun q=>((p-1)*t (X q) (Y q)-s (X q) (Y q))*
    (s (X q) (Y q)+t (X q) (Y q))^(p-1)
  have hP (q : Q) : A q ≤ -(c p)*(B q) := by
    have h := literal_burkholder_majorization p (s (X q) (Y q)) (t (X q) (Y q)) hp (norm_nonneg _) (norm_nonneg _)
    exact h.trans_eq (by dsimp [B]; ring)
  have hInt := integral_mono_ae (hS.sub (hT.const_mul _)) (hB.const_mul (-(c p))) (Filter.Eventually.of_forall hP)
  change (∫ q,(s (X q) (Y q))^p-(p-1)^p*(t (X q) (Y q))^p ∂μ)≤∫ q,-(c p)*B q ∂μ at hInt
  rw [integral_sub hS (hT.const_mul _), integral_const_mul, integral_const_mul] at hInt
  have hc := c_ge_one p hp
  have hB0 : 0≤∫ q,B q ∂μ := hBurk
  nlinarith only [hInt,mul_nonneg (show 0≤c p by linarith) hB0]

#print axioms IwaniecMartin.literal_mellin_intervalIntegrable
#print axioms IwaniecMartin.literal_mellin_on_cap
#print axioms IwaniecMartin.literal_mellin_joint_integrable
#print axioms IwaniecMartin.literal_mellin_burkholder_integral
#print axioms IwaniecMartin.literal_torus_power_inequality
end IwaniecMartin
