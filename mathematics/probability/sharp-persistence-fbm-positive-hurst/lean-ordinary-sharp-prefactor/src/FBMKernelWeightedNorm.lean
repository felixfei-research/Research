import FBMKernelModes
import FBMPositiveCompactProjection

/-!
Full-space weighted norm for the actual killed fBM kernel. The
additional norm of the killed-off component lets the spectral proof
work on the already verified stationary-state L² space, without
postulating an equivalence with a differently named restricted space.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
local notation "E" => (Lp ℝ 2 m)
local notation "End" => (E →L[ℝ] E)

theorem realL2_abs_smul_eq (c : ℝ) (x : E) : |c • x| = |c| • |x| := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (c • x),Lp.coeFn_smul c x,
    Lp.coeFn_smul (|c| : ℝ) (|x| : E),Lp.coeFn_abs x] with y hf hy hk hx
  simp only [hf,hy,hk,hx,Pi.smul_apply,smul_eq_mul,abs_mul]

theorem realL2_indicator_supported {D : Set X} (hD : MeasurableSet D)
    {x : E} (hx : x = wallMaskL2 m hD x) :
    ∀ᵐ y ∂m, y ∉ D → x y = 0 := by
  filter_upwards [wallMaskL2Fun_ae m hD x] with y hy hd
  have hx' : x y = wallMaskL2Fun m hD x y := congrArg (fun f : E ↦ f y) hx
  exact hx'.trans (hy.trans (Set.indicator_of_notMem hd _))

theorem realL2_abs_nonneg_pairing {v x : E} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ ⟪v,x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg v).mpr hv,(Lp.coeFn_nonneg x).mpr hx] with y hy hz
  simpa only [RCLike.inner_apply',RCLike.conj_to_real] using mul_nonneg hy hz

def killedWeightedNorm {D : Set X} (hD : MeasurableSet D) (v x : E) : ℝ :=
  ⟪v,|x|⟫_ℝ + ‖x-wallMaskL2 m hD x‖

theorem continuous_killedWeightedNorm {D : Set X} (hD : MeasurableSet D) (v : E) :
    Continuous (killedWeightedNorm m hD v) := by
  have hAbs : LipschitzWith 1 (fun x : E ↦ |x|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one,one_mul,dist_eq_norm]
      exact norm_abs_sub_abs x y
  have hSub : Continuous (fun x : E ↦ x-wallMaskL2 m hD x) :=
    continuous_id.sub (wallMaskL2 m hD).continuous
  exact ((innerSL ℝ v).continuous.comp hAbs.continuous).add hSub.norm

theorem killedWeightedNorm_nonnegative {D : Set X} (hD : MeasurableSet D) {v : E}
    (hv : 0 ≤ v) (x : E) : 0 ≤ killedWeightedNorm m hD v x :=
  add_nonneg (realL2_abs_nonneg_pairing m hv (abs_nonneg x)) (norm_nonneg _)

theorem killedWeightedNorm_definite {D : Set X} (hD : MeasurableSet D) {v : E}
    (hv : 0 ≤ v) (hvp : ∀ᵐ x ∂m.restrict D, 0 < v x) {x : E} (hx : x ≠ 0) :
    0 < killedWeightedNorm m hD v x := by
  by_cases hMx : x = wallMaskL2 m hD x
  · have hxs := realL2_indicator_supported m hD hMx
    have hAbsSupp : ∀ᵐ y ∂m, y ∉ D → (|x| : E) y = 0 := by
      filter_upwards [hxs,Lp.coeFn_abs x] with y hy hA hd
      rw [hA,hy hd,abs_zero]
    have hAbsNe : (|x| : E) ≠ 0 := by
      intro h
      have hN := norm_abs_eq_norm x
      rw [h,norm_zero] at hN
      exact hx (norm_eq_zero.mp hN.symm)
    have hMass := realL2_support_mass_on_domain m hD (|x| : E) hAbsNe hAbsSupp
    have hPos := realL2_positive_inner_on_domain m hD hv (abs_nonneg x) hvp hMass
    exact add_pos_of_pos_of_nonneg hPos (norm_nonneg _)
  · exact add_pos_of_nonneg_of_pos (realL2_abs_nonneg_pairing m hv (abs_nonneg x))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hMx))

theorem killedWeightedNorm_smul {D : Set X} (hD : MeasurableSet D) (v : E) (c : ℝ) (x : E) :
    killedWeightedNorm m hD v (c • x) = |c| * killedWeightedNorm m hD v x := by
  unfold killedWeightedNorm
  rw [realL2_abs_smul_eq,real_inner_smul_right,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,mul_add]

theorem killedWeightedNorm_norm_bound {D : Set X} (hD : MeasurableSet D) (v x : E) :
    killedWeightedNorm m hD v x ≤ (‖v‖+2)*‖x‖ := by
  have hIn := real_inner_le_norm v (|x| : E)
  rw [norm_abs_eq_norm] at hIn
  have hM := (wallMaskL2 m hD).le_of_opNorm_le (norm_wallMaskL2_le m hD) x
  have hN := norm_sub_le x (wallMaskL2 m hD x)
  have h := add_le_add hIn (hN.trans (add_le_add_left hM _))
  simpa only [killedWeightedNorm,one_mul,add_mul,two_mul,add_assoc] using h

theorem killedWeightedNorm_decrease {D : Set X} (hD : MeasurableSet D)
    {S : End} (hS : ConePreserving (realL2PositiveCone m) S)
    {v : E} (hv : 0 ≤ v) (hLeft : S.adjoint v = v)
    (hCut : ∀ x, wallMaskL2 m hD (S x) = S x) (x : E) :
    killedWeightedNorm m hD v (S x) ≤ killedWeightedNorm m hD v x := by
  let A : E := S |x| - |S x|
  have hA : 0 ≤ A := sub_nonneg.mpr (realL2_positiveOperator_abs_le m hS x)
  have h := realL2_abs_nonneg_pairing m hv hA
  change 0 ≤ ⟪v,S |x| - |S x|⟫_ℝ at h
  rw [inner_sub_right,← ContinuousLinearMap.adjoint_inner_left,hLeft] at h
  unfold killedWeightedNorm
  rw [hCut,sub_self,norm_zero,add_zero]
  exact (sub_nonneg.mp h).trans (le_add_of_nonneg_right (norm_nonneg _))

#print axioms killedWeightedNorm_definite
#print axioms killedWeightedNorm_decrease

end PositiveHurstFBM
