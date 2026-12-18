import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.SetToL1
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace SignedTFIM
open scoped RealInnerProductSpace
abbrev GaussianE := EuclideanSpace ℝ (Fin 3)
noncomputable def gaussK (s : ℝ) (x : GaussianE) : ℝ := Real.exp (-(s^2 * ‖x‖^2))
noncomputable def gaussD (s : ℝ) (x v : GaussianE) : ℝ := (-2*s^2*⟪x,v⟫)*gaussK s x
noncomputable def gaussDD (s : ℝ) (x v w : GaussianE) : ℝ :=
  (4*s^4*⟪x,v⟫*⟪x,w⟫-2*s^2*⟪v,w⟫)*gaussK s x
noncomputable def gaussDDD (s : ℝ) (x v w z : GaussianE) : ℝ :=
  (-8*s^6*⟪x,v⟫*⟪x,w⟫*⟪x,z⟫+
   4*s^4*(⟪z,v⟫*⟪x,w⟫+⟪x,v⟫*⟪z,w⟫+⟪v,w⟫*⟪x,z⟫))*gaussK s x
theorem gaussLineInner (x v w : GaussianE) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ⟪x+r•v,w⟫) ⟪v,w⟫ t := by
  simpa [inner_add_left,real_inner_smul_left] using
    (((hasDerivAt_id t).mul_const ⟪v,w⟫).const_add ⟪x,w⟫)
theorem gaussLineK (s : ℝ) (x v : GaussianE) (t : ℝ) :
    HasDerivAt (fun r : ℝ => gaussK s (x+r•v)) (gaussD s (x+t•v) v) t := by
  have hl := ((hasDerivAt_id t).smul_const v).const_add x
  have hn := hl.norm_sq
  have he := (hn.const_mul (-(s^2))).exp
  convert he using 1
  · ext r
    unfold gaussK
    congr 1
    simp [neg_mul]
  · unfold gaussD gaussK
    simp only [id_eq,one_smul]
    ring
theorem gaussLineD (s : ℝ) (x v w : GaussianE) (t : ℝ) :
    HasDerivAt (fun r : ℝ => gaussD s (x+r•w) v) (gaussDD s (x+t•w) v w) t := by
  have h := ((gaussLineInner x w v t).const_mul (-2*s^2)).mul (gaussLineK s x w t)
  convert h using 1
  unfold gaussD gaussDD
  rw [real_inner_comm w v]
  ring
theorem gaussLineDD (s : ℝ) (x v w z : GaussianE) (t : ℝ) :
    HasDerivAt (fun r : ℝ => gaussDD s (x+r•z) v w) (gaussDDD s (x+t•z) v w z) t := by
  have hA := (((gaussLineInner x z v t).const_mul (4*s^4)).mul (gaussLineInner x z w t)).sub_const (2*s^2*⟪v,w⟫)
  have h := hA.mul (gaussLineK s x z t)
  convert h using 1
  simp only [gaussD, gaussDD, gaussDDD,Pi.mul_apply]
  ring
theorem gaussDDD_permute (s : ℝ) (x v w z : GaussianE) :
    gaussDDD s x v w z = gaussDDD s x z w v := by
  unfold gaussDDD
  rw [real_inner_comm z v]
  ring
#print axioms gaussLineDD
#print axioms gaussDDD_permute
end SignedTFIM

namespace SignedTFIM
open scoped RealInnerProductSpace
theorem gaussTraceDDD (s : ℝ) (x v : GaussianE) :
    (∑ i : Fin 3, gaussDDD s x v (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      (20*s^4-8*s^6*‖x‖^2)*⟪x,v⟫*gaussK s x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hnorm (i : Fin 3) : ⟪e i,e i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,e.orthonormal.1 i]; norm_num
  have he1 (i : Fin 3) : ⟪e i,v⟫ = v i := EuclideanSpace.basisFun_inner (Fin 3) ℝ v i
  have he2 (i : Fin 3) : ⟪x,e i⟫ = x i := EuclideanSpace.inner_basisFun_real (Fin 3) x i
  have he3 (i : Fin 3) : ⟪v,e i⟫ = v i := EuclideanSpace.inner_basisFun_real (Fin 3) v i
  have hsum : (∑ i : Fin 3, x i * v i) = ⟪x,v⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl (by intro i _; change x i*v i=v i*x i; ring)
  have hsquare : (∑ i : Fin 3, x i * x i) = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]; rfl
  change (∑ i : Fin 3, gaussDDD s x v (e i) (e i)) = _
  simp_rw [gaussDDD,hnorm,he1,he2,he3]
  have halg (y b : ℝ) :
      (-8*s^6*⟪x,v⟫*y*y + 4*s^4*(b*y+⟪x,v⟫*1+b*y))*gaussK s x =
        ((-8*s^6*⟪x,v⟫)*(y*y) + (8*s^4)*(y*b) + 4*s^4*⟪x,v⟫)*gaussK s x := by ring
  simp_rw [halg,← Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,hsquare,hsum]
  simp <;> left <;> ring
theorem gaussTraceDDD_primitive (x v : GaussianE) (s : ℝ) :
    HasDerivAt (fun a : ℝ => 4*a^5*⟪x,v⟫*gaussK a x)
      (∑ i : Fin 3, gaussDDD s x v (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) s := by
  rw [gaussTraceDDD]
  have he := ((((hasDerivAt_id s).pow 2).mul_const (‖x‖^2)).neg).exp
  have hp := (((hasDerivAt_id s).pow 5).const_mul 4).mul_const ⟪x,v⟫
  have h := hp.mul he
  convert h using 1
  simp only [id_eq,mul_one,gaussK,Pi.neg_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat]
  ring
#print axioms gaussTraceDDD_primitive
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology
theorem gaussianCompact_differentiate {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y)
    (K : Set Y) (hK : IsCompact K) (hKm : MeasurableSet K) (hfin : μ K ≠ ⊤)
    (F F' : ℝ → Y → ℝ) (hF : Continuous (fun p : ℝ × Y => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × Y => F' p.1 p.2))
    (hD : ∀ t y, HasDerivAt (F · y) (F' t y) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ y in K, F r y ∂μ) (∫ y in K, F' t y ∂μ) t := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hF'.continuousOn
  have hbound : ∀ᵐ y ∂μ.restrict K, ∀ x ∈ ball t 1, ‖F' x y‖ ≤ C := by
    apply (ae_restrict_mem hKm).mono
    intro y hy x hx
    exact hC (x,y) ⟨ball_subset_closedBall hx,hy⟩
  have hFi (u : ℝ) : Continuous (F u) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hF'i (u : ℝ) : Continuous (F' u) :=
    hF'.comp (continuous_const.prodMk continuous_id)
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa [Measure.restrict_apply hKm] using lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hFi t).continuousOn
  have hI : Integrable (F t) (μ.restrict K) :=
    (integrable_const B).mono' (hFi t).aestronglyMeasurable ((ae_restrict_mem hKm).mono hB)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
    (.of_forall (fun u => (hFi u).aestronglyMeasurable)) hI (hF'i t).aestronglyMeasurable
    hbound (integrable_const C) (ae_of_all _ (fun y u _ => hD u y))).2
#print axioms gaussianCompact_differentiate
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable def gaussBallPotential (a b : ℝ) (c v x : GaussianE) (r : ℝ) : ℝ :=
  ∫ p in (Ioc a b) ×ˢ closedBall c r, gaussD p.1 (x-p.2) v ∂(volume.prod volume)
noncomputable def gaussBallPotentialD (a b : ℝ) (c v x w : GaussianE) (r : ℝ) : ℝ :=
  ∫ p in (Ioc a b) ×ˢ closedBall c r, gaussDD p.1 (x-p.2) v w ∂(volume.prod volume)
noncomputable def gaussBallPotentialDD (a b : ℝ) (c v x w z : GaussianE) (r : ℝ) : ℝ :=
  ∫ p in (Ioc a b) ×ˢ closedBall c r, gaussDDD p.1 (x-p.2) v w z ∂(volume.prod volume)
theorem gaussBallPotential_first_line (a b : ℝ) (c v x w : GaussianE) (r : ℝ) :
    HasDerivAt (fun t : ℝ => gaussBallPotential a b c v (x+t•w) r)
      (gaussBallPotentialD a b c v x w r) 0 := by
  let K := Ioc a b ×ˢ closedBall c r
  let K' := Icc a b ×ˢ closedBall c r
  let μ := (volume : Measure ℝ).prod (volume : Measure GaussianE)
  have hKsub : K ⊆ K' := fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩
  have hK : MeasurableSet K := measurableSet_Ioc.prod isClosed_closedBall.measurableSet
  have hK' : MeasurableSet K' := measurableSet_Icc.prod isClosed_closedBall.measurableSet
  have hcmp : IsCompact K' := isCompact_Icc.prod (isCompact_closedBall c r)
  have hfinite : μ.restrict K K' ≠ ⊤ := by
    rw [Measure.restrict_apply hK',inter_eq_right.mpr hKsub]
    exact (lt_of_le_of_lt (measure_mono hKsub) hcmp.measure_lt_top).ne
  have hrestrict : (μ.restrict K).restrict K' = μ.restrict K := by
    rw [Measure.restrict_restrict hK',inter_eq_right.mpr hKsub]
  let F := fun (t : ℝ) (p : ℝ × GaussianE) => gaussD p.1 (x+t•w-p.2) v
  let F' := fun (t : ℝ) (p : ℝ × GaussianE) => gaussDD p.1 (x+t•w-p.2) v w
  have hF : Continuous (fun p : ℝ × (ℝ × GaussianE) => F p.1 p.2) := by
    unfold F gaussD gaussK; fun_prop
  have hF' : Continuous (fun p : ℝ × (ℝ × GaussianE) => F' p.1 p.2) := by
    unfold F' gaussDD gaussK; fun_prop
  have hline (t : ℝ) (p : ℝ × GaussianE) : HasDerivAt (F · p) (F' t p) t := by
    simpa [F,F',sub_add_eq_add_sub] using gaussLineD p.1 (x-p.2) v w t
  have h := gaussianCompact_differentiate (μ.restrict K) K' hcmp hK' hfinite F F' hF hF' hline 0
  simp only [hrestrict] at h
  simpa [gaussBallPotential,gaussBallPotentialD,F,F',K,μ] using h
theorem gaussBallPotential_second_line (a b : ℝ) (c v x w z : GaussianE) (r : ℝ) :
    HasDerivAt (fun t : ℝ => gaussBallPotentialD a b c v (x+t•z) w r)
      (gaussBallPotentialDD a b c v x w z r) 0 := by
  let K := Ioc a b ×ˢ closedBall c r
  let K' := Icc a b ×ˢ closedBall c r
  let μ := (volume : Measure ℝ).prod (volume : Measure GaussianE)
  have hKsub : K ⊆ K' := fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩
  have hK' : MeasurableSet K' := measurableSet_Icc.prod isClosed_closedBall.measurableSet
  have hcmp : IsCompact K' := isCompact_Icc.prod (isCompact_closedBall c r)
  have hfinite : μ.restrict K K' ≠ ⊤ := by
    rw [Measure.restrict_apply hK',inter_eq_right.mpr hKsub]
    exact (lt_of_le_of_lt (measure_mono hKsub) hcmp.measure_lt_top).ne
  have hrestrict : (μ.restrict K).restrict K' = μ.restrict K := by
    rw [Measure.restrict_restrict hK',inter_eq_right.mpr hKsub]
  let F := fun (t : ℝ) (p : ℝ × GaussianE) => gaussDD p.1 (x+t•z-p.2) v w
  let F' := fun (t : ℝ) (p : ℝ × GaussianE) => gaussDDD p.1 (x+t•z-p.2) v w z
  have hF : Continuous (fun p : ℝ × (ℝ × GaussianE) => F p.1 p.2) := by
    unfold F gaussDD gaussK; fun_prop
  have hF' : Continuous (fun p : ℝ × (ℝ × GaussianE) => F' p.1 p.2) := by
    unfold F' gaussDDD gaussK; fun_prop
  have hline (t : ℝ) (p : ℝ × GaussianE) : HasDerivAt (F · p) (F' t p) t := by
    simpa [F,F',sub_add_eq_add_sub] using gaussLineDD p.1 (x-p.2) v w z t
  have h := gaussianCompact_differentiate (μ.restrict K) K' hcmp hK' hfinite F F' hF hF' hline 0
  simp only [hrestrict] at h
  simpa [gaussBallPotentialD,gaussBallPotentialDD,F,F',K,μ] using h
#print axioms gaussBallPotential_first_line
#print axioms gaussBallPotential_second_line
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable def gaussBallTraceFlux (a b : ℝ) (c v x : GaussianE) (r : ℝ) : ℝ :=
  ∫ y in closedBall c r, (4*b^5*⟪x-y,v⟫*gaussK b (x-y) - 4*a^5*⟪x-y,v⟫*gaussK a (x-y))
theorem gaussBallPotential_trace_integral (a b : ℝ) (hab : a≤b) (c v x : GaussianE) (r : ℝ) :
    (∑ i : Fin 3, gaussBallPotentialDD a b c v x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) r) = gaussBallTraceFlux a b c v x r := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure GaussianE).restrict (closedBall c r)
  let W := fun (i : Fin 3) (p : ℝ × GaussianE) => gaussDDD p.1 (x-p.2) v (e i) (e i)
  have hP := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure GaussianE))
      (s := Ioc a b) (t := closedBall c r)
  have hJ (i : Fin 3) : Integrable (W i) (μ.prod ν) := by
    have hC : Continuous (W i) := by unfold W gaussDDD gaussK; fun_prop
    rw [hP]
    exact (hC.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall c r))).mono_set
      (fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩)
  change (∑ i : Fin 3, ∫ p in (Ioc a b) ×ˢ closedBall c r, W i p ∂(volume.prod volume)) = _
  simp_rw [← hP]
  rw [← integral_finset_sum _ (fun i _ => hJ i)]
  have hSumInt : Integrable (fun p => ∑ i : Fin 3, W i p) (μ.prod ν) := integrable_finset_sum _ (fun i _ => hJ i)
  rw [integral_prod_symm _ hSumInt]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let T := fun s => ∑ i : Fin 3, gaussDDD s (x-y) v (e i) (e i)
  change (∫ s in Ioc a b, T s) = _
  have ht : Continuous T := by unfold T gaussDDD gaussK; fun_prop
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => gaussTraceDDD_primitive (x-y) v s) (ht.intervalIntegrable _ _)
#print axioms gaussBallPotential_trace_integral
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable def gaussBallScalar (s : ℝ) (c x : GaussianE) (r : ℝ) : ℝ :=
  ∫ y in closedBall c r, gaussK s (x-y)
theorem gaussBallScalar_line (s : ℝ) (c x v : GaussianE) (r : ℝ) :
    HasDerivAt (fun t : ℝ => gaussBallScalar s c (x+t•v) r)
      (∫ y in closedBall c r, gaussD s (x-y) v) 0 := by
  let F := fun (t : ℝ) (y : GaussianE) => gaussK s (x+t•v-y)
  let F' := fun (t : ℝ) (y : GaussianE) => gaussD s (x+t•v-y) v
  have hF : Continuous (fun p : ℝ × GaussianE => F p.1 p.2) := by
    unfold F gaussK; fun_prop
  have hF' : Continuous (fun p : ℝ × GaussianE => F' p.1 p.2) := by
    unfold F' gaussD gaussK; fun_prop
  have hline (t : ℝ) (y : GaussianE) : HasDerivAt (F · y) (F' t y) t := by
    simpa [F,F',sub_add_eq_add_sub] using gaussLineK s (x-y) v t
  have h := gaussianCompact_differentiate volume (closedBall c r) (isCompact_closedBall c r)
    isClosed_closedBall.measurableSet (measure_closedBall_lt_top).ne F F' hF hF' hline 0
  simpa [gaussBallScalar,F,F'] using h
noncomputable def gaussBallFluxField (a b : ℝ) (c v x : GaussianE) (r : ℝ) : GaussianE :=
  ((-2*b^3*gaussBallScalar b c x r)+(2*a^3*gaussBallScalar a c x r)) • v
theorem gaussBallFluxField_trace (a b : ℝ) (c v x : GaussianE) (r : ℝ) :
    ∑ i : Fin 3, deriv (fun t : ℝ =>
      gaussBallFluxField a b c v (x+t•(EuclideanSpace.basisFun (Fin 3) ℝ i)) r i) 0
      = gaussBallTraceFlux a b c v x r := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let T s (i : Fin 3) := fun y : GaussianE => gaussD s (x-y) (e i)
  let ν := (volume : Measure GaussianE).restrict (closedBall c r)
  have hI s (i : Fin 3) : Integrable (T s i) ν := by
    have hC : Continuous (T s i) := by unfold T gaussD gaussK; fun_prop
    exact hC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hD (i : Fin 3) :
      deriv (fun t : ℝ => gaussBallFluxField a b c v (x+t•e i) r i) 0 =
        ((-2*b^3)*(∫ y, T b i y ∂ν)+(2*a^3)*(∫ y, T a i y ∂ν))*v i := by
    exact ((((gaussBallScalar_line b c x (e i) r).const_mul (-2*b^3)).add
      ((gaussBallScalar_line a c x (e i) r).const_mul (2*a^3))).mul_const (v i)).deriv
  change (∑ i : Fin 3, deriv (fun t : ℝ => gaussBallFluxField a b c v (x+t•e i) r i) 0) = _
  simp_rw [hD,← integral_const_mul,← integral_add ((hI b _).const_mul _) ((hI a _).const_mul _),
    ← integral_mul_const]
  have hIf (i : Fin 3) : Integrable (fun y => ((-2*b^3)*T b i y+(2*a^3)*T a i y)*v i) ν :=
    (((hI b i).const_mul _).add ((hI a i).const_mul _)).mul_const _
  rw [← integral_finset_sum _ (fun i _ => hIf i)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  unfold T
  have hE (i : Fin 3) : ⟪x-y,e i⟫=(x-y) i := EuclideanSpace.inner_basisFun_real (Fin 3) (x-y) i
  have hsum : ∑ i : Fin 3, (x-y) i * v i = ⟪x-y,v⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl (by intro i _; change (x-y) i*v i=v i*(x-y) i; ring)
  simp_rw [gaussD,hE]
  have hAlg (p q : ℝ) :
      ((-2*b^3)*(-2*b^2*p*gaussK b (x-y))+(2*a^3)*(-2*a^2*p*gaussK a (x-y)))*q =
       (4*b^5*gaussK b (x-y)-4*a^5*gaussK a (x-y))*(p*q) := by ring
  simp_rw [hAlg,← Finset.mul_sum,hsum]
  ring
#print axioms gaussBallFluxField_trace
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable def gaussSmearPotential {ι : Type*} [Fintype ι]
    (a b r : ℝ) (c v : ι → GaussianE) (x : GaussianE) : ℝ :=
  ∑ i, gaussBallPotential a b (c i) (v i) x r
noncomputable def gaussSmearPotentialD {ι : Type*} [Fintype ι]
    (a b r : ℝ) (c v : ι → GaussianE) (x w : GaussianE) : ℝ :=
  ∑ i, gaussBallPotentialD a b (c i) (v i) x w r
noncomputable def gaussSmearFlux {ι : Type*} [Fintype ι]
    (a b r : ℝ) (c v : ι → GaussianE) (x : GaussianE) : GaussianE :=
  ∑ i, gaussBallFluxField a b (c i) (v i) x r
theorem gaussSmearPotential_first_line {ι : Type*} [Fintype ι]
    (a b r : ℝ) (c v : ι → GaussianE) (x w : GaussianE) :
    HasDerivAt (fun t : ℝ => gaussSmearPotential a b r c v (x+t•w))
      (gaussSmearPotentialD a b r c v x w) 0 :=
  HasDerivAt.fun_sum (fun i _ => gaussBallPotential_first_line a b (c i) (v i) x w r)
theorem gaussSmearPotential_trace_identity {ι : Type*} [Fintype ι]
    (a b r : ℝ) (hab : a ≤ b) (c v : ι → GaussianE) (x : GaussianE) :
    (∑ j : Fin 3, deriv (fun t : ℝ => gaussSmearPotentialD a b r c v
        (x+t•(EuclideanSpace.basisFun (Fin 3) ℝ j)) (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0) =
    ∑ j : Fin 3, deriv (fun t : ℝ => gaussSmearFlux a b r c v
        (x+t•(EuclideanSpace.basisFun (Fin 3) ℝ j)) j) 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hD (j : Fin 3) :
      deriv (fun t : ℝ => gaussSmearPotentialD a b r c v (x+t•e j) (e j)) 0 =
        ∑ i, gaussBallPotentialDD a b (c i) (v i) x (e j) (e j) r :=
    (HasDerivAt.fun_sum (fun i _ => gaussBallPotential_second_line a b (c i) (v i) x (e j) (e j) r)).deriv
  have hF (i : ι) (j : Fin 3) : DifferentiableAt ℝ
      (fun t : ℝ => gaussBallFluxField a b (c i) (v i) (x+t•e j) r j) 0 :=
    ((((gaussBallScalar_line b (c i) x (e j) r).const_mul (-2*b^3)).add
      ((gaussBallScalar_line a (c i) x (e j) r).const_mul (2*a^3))).mul_const (v i j)).differentiableAt
  have hS (j : Fin 3) :
      deriv (fun t : ℝ => gaussSmearFlux a b r c v (x+t•e j) j) 0 =
        ∑ i, deriv (fun t : ℝ => gaussBallFluxField a b (c i) (v i) (x+t•e j) r j) 0 := by
    have hEq : (fun t : ℝ => gaussSmearFlux a b r c v (x+t•e j) j) =
        (fun t : ℝ => ∑ i, gaussBallFluxField a b (c i) (v i) (x+t•e j) r j) := by
      funext t
      exact map_sum (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j) _ _
    rw [hEq]
    exact (HasDerivAt.fun_sum (fun i _ => (hF i j).hasDerivAt)).deriv
  change (∑ j : Fin 3, deriv (fun t : ℝ => gaussSmearPotentialD a b r c v (x+t•e j) (e j)) 0) =
    ∑ j : Fin 3, deriv (fun t : ℝ => gaussSmearFlux a b r c v (x+t•e j) j) 0
  simp_rw [hD,hS]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ =>
    (gaussBallPotential_trace_integral a b hab (c i) (v i) x r).trans
      (gaussBallFluxField_trace a b (c i) (v i) x r).symm)
#print axioms gaussSmearPotential_trace_identity
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
theorem gauss_ball_far_bounds (a b : ℝ) (ha : 0≤a)
    (c x y v w : GaussianE) (r : ℝ) (hy : y∈closedBall c r)
    (hx : 2*(‖c‖+r) ≤ ‖x‖) {s : ℝ} (hs : s∈Icc a b) :
    ‖gaussD s (x-y) v‖ ≤ 3*b^2*‖x‖*‖v‖ * Real.exp (-(a^2/4*‖x‖^2)) ∧
    ‖gaussDD s (x-y) v w‖ ≤ (9*b^4*‖x‖^2+2*b^2)*‖v‖*‖w‖ * Real.exp (-(a^2/4*‖x‖^2)) := by
  have hyr : ‖y-c‖≤r := hy
  have hy' : ‖y‖ ≤ ‖c‖+r := by
    calc
      ‖y‖ = ‖(y-c)+c‖ := by rw [sub_add_cancel]
      _ ≤ ‖y-c‖+‖c‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hupper : ‖x-y‖ ≤ 3/2*‖x‖ := (norm_sub_le _ _).trans (by linarith)
  have hlower : ‖x‖/2 ≤ ‖x-y‖ := by
    have ht : ‖x‖ ≤ ‖x-y‖+‖y‖ := by simpa using norm_add_le (x-y) y
    linarith
  have hsa : a≤s := hs.1
  have hsb : s≤b := hs.2
  have hs0 : 0≤s := ha.trans hsa
  have hb0 : 0≤b := hs0.trans hs.2
  have hq : a^2/4*‖x‖^2 ≤ s^2*‖x-y‖^2 := by
    calc
      _ = a^2*(‖x‖/2)^2 := by ring
      _ ≤ _ := by gcongr
  have hK0 : 0≤gaussK s (x-y) := Real.exp_nonneg _
  have hK : gaussK s (x-y) ≤ Real.exp (-(a^2/4*‖x‖^2)) := Real.exp_le_exp.mpr (neg_le_neg hq)
  have hIv : ‖⟪x-y,v⟫‖ ≤ (3/2*‖x‖)*‖v‖ :=
    (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (x-y) v : ‖⟪x-y,v⟫‖ ≤ ‖x-y‖*‖v‖).trans
      (mul_le_mul_of_nonneg_right hupper (norm_nonneg _))
  have hIw : ‖⟪x-y,w⟫‖ ≤ (3/2*‖x‖)*‖w‖ :=
    (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (x-y) w : ‖⟪x-y,w⟫‖ ≤ ‖x-y‖*‖w‖).trans
      (mul_le_mul_of_nonneg_right hupper (norm_nonneg _))
  have hIvw : ‖⟪v,w⟫‖ ≤ ‖v‖*‖w‖ := by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w
  constructor
  · unfold gaussD
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg hK0,_root_.norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),
      Real.norm_of_nonneg (sq_nonneg s)]
    calc
      _ ≤ 2*b^2*((3/2*‖x‖)*‖v‖)*Real.exp (-(a^2/4*‖x‖^2)) := by gcongr
      _ = _ := by ring
  · unfold gaussDD
    rw [norm_mul,Real.norm_of_nonneg hK0]
    apply mul_le_mul _ hK hK0 (by positivity)
    calc
      _ ≤ ‖4*s^4*⟪x-y,v⟫*⟪x-y,w⟫‖+‖2*s^2*⟪v,w⟫‖ := norm_sub_le _ _
      _ ≤ 4*b^4*((3/2*‖x‖)*‖v‖)*((3/2*‖x‖)*‖w‖)+2*b^2*(‖v‖*‖w‖) := by
        simp only [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤4),
          Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),Real.norm_of_nonneg (pow_nonneg hs0 _)]
        gcongr
      _ = _ := by ring
#print axioms gauss_ball_far_bounds
end SignedTFIM
namespace SignedTFIM
open MeasureTheory Set Metric
open scoped ENNReal
abbrev GaussianDecayE := EuclideanSpace ℝ (Fin 3)
theorem gauss_exp_decay_integrable (q : ℝ) (hq : 0<q) :
    Integrable (fun x : GaussianDecayE => Real.exp (-q * ‖x‖)) := by
  let A := fun n : ℕ => {x : GaussianDecayE | (n:ℝ)≤‖x‖ ∧ ‖x‖≤(n:ℝ)+1}
  let V := (volume : Measure GaussianDecayE) (closedBall 0 1)
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hA (n : ℕ) : volume (A n) ≤ ENNReal.ofReal ((n:ℝ)+1)^3*V := by
    have hs : A n ⊆ closedBall 0 ((n:ℝ)+1) := fun x hx => by simpa using hx.2
    apply (measure_mono hs).trans
    rw [Measure.addHaar_closedBall' volume (0:GaussianDecayE) (by positivity),
      finrank_euclideanSpace,Fintype.card_fin,ENNReal.ofReal_pow (by positivity)]
  have hAM (n : ℕ) : MeasurableSet (A n) := (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hcover : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall; intro x
    exact mem_iUnion.mpr ⟨⌊‖x‖⌋₊,Nat.floor_le (norm_nonneg _),(Nat.lt_floor_add_one _).le⟩
  have hq1 : ‖Real.exp (-q)‖<1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    simpa [Real.exp_lt_one_iff] using neg_lt_zero.mpr hq
  have hs : Summable (fun n : ℕ => ((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ))) := by
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 3 hq1)
    have h' := h.mul_right (Real.exp q)
    convert h' using 1
    funext n
    rw [Nat.cast_add,Nat.cast_one,← Real.exp_nat_mul]
    rw [mul_assoc,← Real.exp_add]
    congr 2
    push_cast
    ring
  have hinfty : (∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ)))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  constructor
  · fun_prop
  · rw [hasFiniteIntegral_iff_enorm]
    calc
      _ = ∫⁻ x in ⋃ n, A n, ‖Real.exp (-q*‖x‖)‖ₑ := by rw [hcover,Measure.restrict_univ]
      _ ≤ ∑' n, ∫⁻ x in A n, ‖Real.exp (-q*‖x‖)‖ₑ := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ)))*V := by
        apply ENNReal.tsum_le_tsum
        intro n
        calc
          _ ≤ ∫⁻ _ in A n, ENNReal.ofReal (Real.exp (-q*(n:ℝ))) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem (hAM n)] with x hx
            rw [Real.enorm_of_nonneg (Real.exp_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hx.1]))
          _ = ENNReal.ofReal (Real.exp (-q*(n:ℝ))) * volume (A n) := by simp
          _ ≤ _ := by
            refine (mul_le_mul_left' (hA n) _).trans_eq ?_
            rw [← ENNReal.ofReal_pow (by positivity),← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),mul_comm (Real.exp _)]
      _ = (∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)^3 * Real.exp (-q*(n:ℝ)))) * V := ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top hinfty (lt_top_iff_ne_top.mpr hV)
#print axioms gauss_exp_decay_integrable
end SignedTFIM

namespace SignedTFIM
open MeasureTheory
theorem gauss_even_decay_integrable (q : ℝ) (hq : 0<q) (m : ℕ) :
    Integrable (fun x : GaussianDecayE => (‖x‖^2)^m * Real.exp (-q*‖x‖^2)) := by
  let C : ℝ := (2/q)^m * m.factorial * Real.exp (q/2)
  apply ((gauss_exp_decay_integrable (q/2) (by positivity)).const_mul C).mono'
  · fun_prop
  · apply ae_of_all
    intro x
    let T := q/2 * ‖x‖^2
    have hT : 0≤T := by positivity
    have hm : T^m ≤ (m.factorial:ℝ)*Real.exp T := by
      simpa [mul_comm] using (div_le_iff₀ (show (0:ℝ)<m.factorial by positivity)).mp (Real.pow_div_factorial_le_exp T hT m)
    have heq : ‖x‖^2 = (2/q)*T := by unfold T; field_simp [hq.ne']
    have hh : Real.exp T*Real.exp (-q*‖x‖^2) = Real.exp (-(q/2)*‖x‖^2) := by
      rw [← Real.exp_add]; congr 1; unfold T; ring
    have hle : Real.exp (-(q/2)*‖x‖^2) ≤ Real.exp (q/2)*Real.exp (-(q/2)*‖x‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (div_nonneg hq.le (by norm_num : (0:ℝ)≤2)) (sq_nonneg (‖x‖-1/2))]
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ = (2/q)^m * T^m * Real.exp (-q*‖x‖^2) := by nth_rw 1 [heq]; rw [mul_pow]
      _ ≤ (2/q)^m * ((m.factorial:ℝ)*Real.exp T) * Real.exp (-q*‖x‖^2) := by gcongr
      _ = ((2/q)^m*(m.factorial:ℝ))*Real.exp (-(q/2)*‖x‖^2) := by rw [←hh]; ring
      _ ≤ C*Real.exp (-(q/2)*‖x‖) := by
        unfold C
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hle (show 0 ≤ (2/q)^m*(m.factorial:ℝ) by positivity)
#print axioms gauss_even_decay_integrable
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
theorem gauss_memLp_of_far_bound {V : Type*} [NormedAddCommGroup V]
    (f : GaussianDecayE → V) (hf : Continuous f)
    {q B R : ℝ} (hq : 0<q) (hB : 0≤B) (m : ℕ)
    (hfar : ∀ x, R < ‖x‖ → ‖f x‖ ≤ B*((‖x‖^2)^m+1)*Real.exp (-q*‖x‖^2)) :
    MemLp f 2 volume := by
  let S := closedBall (0:GaussianDecayE) R
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:GaussianDecayE) R).exists_bound_of_continuousOn hf.continuousOn
  let g := fun x : GaussianDecayE => 2*B^2*((‖x‖^2)^(2*m)*Real.exp (-(2*q)*‖x‖^2)) +
      2*B^2*((‖x‖^2)^(0:ℕ)*Real.exp (-(2*q)*‖x‖^2))
  have hg : Integrable g := ((gauss_even_decay_integrable (2*q) (by positivity) (2*m)).const_mul _).add
      ((gauss_even_decay_integrable (2*q) (by positivity) 0).const_mul _)
  have hloc : Integrable (S.indicator (fun _ => C^2)) := by
    rw [integrable_indicator_iff hS]
    exact integrableOn_const measure_closedBall_lt_top.ne
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  apply (hloc.add hg).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖f x‖^2 ≤ S.indicator (fun _ => C^2) x + g x
  have hgn : 0 ≤ g x := by unfold g; positivity
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hC x hx) 2).trans (le_add_of_nonneg_right hgn)
  · rw [indicator_of_notMem hx,zero_add]
    have hb := hfar x (not_le.mp (by simpa [S] using hx))
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    unfold g
    rw [pow_zero,one_mul,show 2*m=m+m by omega,pow_add]
    have he : Real.exp (-(2*q)*‖x‖^2) = (Real.exp (-q*‖x‖^2))^2 := by
      rw [show (Real.exp (-q * ‖x‖ ^ 2)) ^ 2 = Real.exp (-q * ‖x‖ ^ 2) * Real.exp (-q * ‖x‖ ^ 2) from pow_two _, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    let X := (‖x‖^2)^m
    let E := Real.exp (-q*‖x‖^2)
    change (B*(X+1)*E)^2 ≤ 2*B^2*(X*X*E^2)+2*B^2*E^2
    nlinarith [sq_nonneg (B*E*(X-1))]
#print axioms gauss_memLp_of_far_bound
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology
theorem gaussianCompact_continuous {Y E V : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] [MetricSpace E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure Y)
    (K : Set Y) (hK : IsCompact K) (hKm : MeasurableSet K) (hfin : μ K ≠ ⊤)
    (F : E → Y → V) (hF : Continuous (fun p : E × Y => F p.1 p.2)) :
    Continuous (fun r => ∫ y in K, F r y ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hF.continuousOn
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa [Measure.restrict_apply hKm] using lt_top_iff_ne_top.mpr hfin⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · apply Eventually.of_forall
    intro x
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with x hx
    exact (ae_restrict_mem hKm).mono (fun y hy => hC (x,y) ⟨ball_subset_closedBall hx,hy⟩)
  · exact integrable_const C
  · apply ae_of_all
    intro y
    exact (hF.comp (continuous_id.prodMk continuous_const)).continuousAt
#print axioms gaussianCompact_continuous
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
theorem gaussBallPotential_memLp (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (c v w : GaussianE) (r : ℝ) :
    MemLp (fun x => gaussBallPotential a b c v x r) 2 volume ∧
    MemLp (fun x => gaussBallPotentialD a b c v x w r) 2 volume := by
  let K := Ioc a b ×ˢ closedBall c r
  let K' := Icc a b ×ˢ closedBall c r
  let μ := (volume : Measure ℝ).prod (volume : Measure GaussianE)
  have hsub : K⊆K' := fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩
  have hm : MeasurableSet K := measurableSet_Ioc.prod isClosed_closedBall.measurableSet
  have hm' : MeasurableSet K' := measurableSet_Icc.prod isClosed_closedBall.measurableSet
  have hc : IsCompact K' := isCompact_Icc.prod (isCompact_closedBall c r)
  have hb : μ K < ⊤ := lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top
  have hb' : μ.restrict K K' ≠ ⊤ := by
    rw [Measure.restrict_apply hm',inter_eq_right.mpr hsub]
    exact hb.ne
  have hrestrict : (μ.restrict K).restrict K' = μ.restrict K := by
    rw [Measure.restrict_restrict hm',inter_eq_right.mpr hsub]
  let F := fun (x : GaussianE) (p : ℝ × GaussianE) => gaussD p.1 (x-p.2) v
  let G := fun (x : GaussianE) (p : ℝ × GaussianE) => gaussDD p.1 (x-p.2) v w
  have hF : Continuous (fun p : GaussianE × (ℝ × GaussianE) => F p.1 p.2) := by
    unfold F gaussD gaussK; fun_prop
  have hG : Continuous (fun p : GaussianE × (ℝ × GaussianE) => G p.1 p.2) := by
    unfold G gaussDD gaussK; fun_prop
  have hFcont := gaussianCompact_continuous (μ.restrict K) K' hc hm' hb' F hF
  have hGcont := gaussianCompact_continuous (μ.restrict K) K' hc hm' hb' G hG
  simp only [hrestrict] at hFcont hGcont
  let q := a^2/4
  have hq : 0<q := by unfold q; positivity
  have hmnon : 0≤μ.real K := ENNReal.toReal_nonneg
  let R := 2*(‖c‖+r)
  constructor
  · apply gauss_memLp_of_far_bound _ hFcont hq
       (show 0≤3*b^2*‖v‖*μ.real K by positivity) 1 (R:=R)
    intro x hx
    have hbound : ‖gaussBallPotential a b c v x r‖ ≤
        (3*b^2*‖x‖*‖v‖* Real.exp (-q*‖x‖^2))*μ.real K := by
      apply norm_setIntegral_le_of_norm_le_const_ae hb
      apply (ae_restrict_mem hm).mono
      intro p hp
      simpa [q,neg_mul] using (gauss_ball_far_bounds a b ha.le c x p.2 v w r hp.2 hx.le
        (show p.1∈Icc a b from ⟨hp.1.1.le,hp.1.2⟩)).1
    apply hbound.trans
    have hnorm : ‖x‖≤‖x‖^2+1 := by nlinarith [sq_nonneg (‖x‖-1/2)]
    calc
      _ = (3*b^2*‖v‖*μ.real K) * ‖x‖ * Real.exp (-q*‖x‖^2) := by ring
      _ ≤ _ := by rw [pow_one]; gcongr
  · apply gauss_memLp_of_far_bound _ hGcont hq
       (show 0≤(9*b^4+2*b^2)*‖v‖*‖w‖*μ.real K by positivity) 1 (R:=R)
    intro x hx
    have hbound : ‖gaussBallPotentialD a b c v x w r‖ ≤
        ((9*b^4*‖x‖^2+2*b^2)*‖v‖*‖w‖* Real.exp (-q*‖x‖^2))*μ.real K := by
      apply norm_setIntegral_le_of_norm_le_const_ae hb
      apply (ae_restrict_mem hm).mono
      intro p hp
      simpa [q,neg_mul] using (gauss_ball_far_bounds a b ha.le c x p.2 v w r hp.2 hx.le
        (show p.1∈Icc a b from ⟨hp.1.1.le,hp.1.2⟩)).2
    apply hbound.trans
    have hnorm : 9*b^4*‖x‖^2+2*b^2≤(9*b^4+2*b^2)*(‖x‖^2+1) := by
      nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg ‖x‖),pow_nonneg (hab.trans' ha.le) (4:ℕ)]
    calc
      _ = (9*b^4*‖x‖^2+2*b^2) * (‖v‖*‖w‖*μ.real K)*Real.exp (-q*‖x‖^2) := by ring
      _ ≤ (9*b^4+2*b^2)*(‖x‖^2+1) * (‖v‖*‖w‖*μ.real K)*Real.exp (-q*‖x‖^2) := by gcongr
      _ = _ := by rw [pow_one]; ring
#print axioms gaussBallPotential_memLp
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
noncomputable def gaussSmearField {ι : Type*} [Fintype ι] (c v : ι → GaussianE) (r : ℝ)
    (y : GaussianE) : GaussianE := ∑ i, (closedBall (c i) r).indicator (fun _ => v i) y
theorem gaussSmearField_integrable {ι : Type*} [Fintype ι] (c v : ι → GaussianE) (r : ℝ) :
    Integrable (gaussSmearField c v r) := by
  apply integrable_finset_sum
  intro i hi
  rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
  exact integrableOn_const measure_closedBall_lt_top.ne
theorem gaussSmear_convolution_endpoint {ι : Type*} [Fintype ι]
    (s : ℝ) (c v : ι → GaussianE) (r : ℝ) (x : GaussianE) :
    (∫ y, gaussK s (x-y) • gaussSmearField c v r y) =
      ∑ i, gaussBallScalar s (c i) x r • v i := by
  have hC (i : ι) : Continuous (fun y : GaussianE => gaussK s (x-y) • v i) := by
    unfold gaussK
    fun_prop
  have hI (i : ι) : Integrable (fun y => (closedBall (c i) r).indicator (fun z => gaussK s (x-z) • v i) y) := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact (hC i).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hEq (y : GaussianE) : gaussK s (x-y) • gaussSmearField c v r y =
      ∑ i, (closedBall (c i) r).indicator (fun z => gaussK s (x-z) • v i) y := by
    unfold gaussSmearField
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : y∈closedBall (c i) r
    · simp [hy]
    · simp [hy]
  simp_rw [hEq,integral_finset_sum _ (fun i _ => hI i),
    integral_indicator isClosed_closedBall.measurableSet,integral_smul_const]
  rfl
#print axioms gaussSmear_convolution_endpoint
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology
theorem gaussianCompact_frechet {Y E V : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (μ : Measure Y)
    (K : Set Y) (hK : IsCompact K) (hKm : MeasurableSet K) (hfin : μ K ≠ ⊤)
    (F : E → Y → V) (F' : E → Y → E →L[ℝ] V)
    (hF : Continuous (fun p : E × Y => F p.1 p.2))
    (hF' : Continuous (fun p : E × Y => F' p.1 p.2))
    [ProperSpace E] (hD : ∀ t y, HasFDerivAt (F · y) (F' t y) t) (t : E) :
    HasFDerivAt (fun r => ∫ y in K, F r y ∂μ) (∫ y in K, F' t y ∂μ) t := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hF'.continuousOn
  have hbound : ∀ᵐ y ∂μ.restrict K, ∀ x ∈ ball t 1, ‖F' x y‖ ≤ C := by
    apply (ae_restrict_mem hKm).mono
    intro y hy x hx
    exact hC (x,y) ⟨ball_subset_closedBall hx,hy⟩
  have hFi (u : E) : Continuous (F u) := hF.comp (continuous_const.prodMk continuous_id)
  have hF'i (u : E) : Continuous (F' u) := hF'.comp (continuous_const.prodMk continuous_id)
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa [Measure.restrict_apply hKm] using lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hFi t).continuousOn
  have hI : Integrable (F t) (μ.restrict K) :=
    (integrable_const B).mono' (hFi t).aestronglyMeasurable ((ae_restrict_mem hKm).mono hB)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (by norm_num : (0:ℝ)<1)
    (.of_forall (fun u => (hFi u).aestronglyMeasurable)) hI (hF'i t).aestronglyMeasurable
    hbound (integrable_const C) (ae_of_all _ (fun y u _ => hD u y))
#print axioms gaussianCompact_frechet
end SignedTFIM


namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable def gaussDDlin (s : ℝ) (z v : GaussianE) : GaussianE →L[ℝ] ℝ :=
  gaussK s z • ((4*s^4*⟪z,v⟫) • (innerSL ℝ) z - (2*s^2) • (innerSL ℝ) v)
theorem gaussDDlin_eval (s : ℝ) (z v w : GaussianE) :
    gaussDDlin s z v w = gaussDD s z v w := by
  simp [gaussDDlin,gaussDD]
  ring
theorem gaussBallPotential_fderiv (a b : ℝ) (c v x : GaussianE) (r : ℝ) :
    HasFDerivAt (fun z => gaussBallPotential a b c v z r)
      (∫ p in Ioc a b ×ˢ closedBall c r, gaussDDlin p.1 (x-p.2) v ∂(volume.prod volume)) x := by
  let K := Ioc a b ×ˢ closedBall c r
  let K' := Icc a b ×ˢ closedBall c r
  let μ := (volume : Measure ℝ).prod (volume : Measure GaussianE)
  have hKsub : K ⊆ K' := fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩
  have hK' : MeasurableSet K' := measurableSet_Icc.prod isClosed_closedBall.measurableSet
  have hcmp : IsCompact K' := isCompact_Icc.prod (isCompact_closedBall c r)
  have hfinite : μ.restrict K K' ≠ ⊤ := by
    rw [Measure.restrict_apply hK',inter_eq_right.mpr hKsub]
    exact (lt_of_le_of_lt (measure_mono hKsub) hcmp.measure_lt_top).ne
  have hrestrict : (μ.restrict K).restrict K' = μ.restrict K := by
    rw [Measure.restrict_restrict hK',inter_eq_right.mpr hKsub]
  let F := fun (z : GaussianE) (p : ℝ × GaussianE) => gaussD p.1 (z-p.2) v
  let F' := fun (z : GaussianE) (p : ℝ × GaussianE) => gaussDDlin p.1 (z-p.2) v
  have hF : Continuous (fun p : GaussianE × (ℝ × GaussianE) => F p.1 p.2) := by
    unfold F gaussD gaussK; fun_prop
  have hF' : Continuous (fun p : GaussianE × (ℝ × GaussianE) => F' p.1 p.2) := by
    unfold F' gaussDDlin gaussK; fun_prop
  have hf (z : GaussianE) (p : ℝ × GaussianE) : HasFDerivAt (F · p) (F' z p) z := by
    have hi : DifferentiableAt ℝ (fun y : GaussianE => ⟪y-p.2,v⟫) z := by
      have heq : (fun y : GaussianE => ⟪y-p.2,v⟫) =
          (fun y : GaussianE => (innerSL ℝ) v (y-p.2)) := by ext y; exact real_inner_comm _ _
      rw [heq]
      exact ((innerSL ℝ) v).differentiableAt.comp z (differentiableAt_id.sub_const _)
    have hs : DifferentiableAt ℝ (fun y : GaussianE => ‖y-p.2‖^2) z :=
      ((differentiableAt_id.sub_const p.2).hasFDerivAt.norm_sq).differentiableAt
    have hG : DifferentiableAt ℝ (fun y : GaussianE => gaussK p.1 (y-p.2)) z := by
      unfold gaussK
      simpa [neg_mul] using ((hs.const_mul (-(p.1^2))).hasFDerivAt.exp).differentiableAt
    have hd : DifferentiableAt ℝ (F · p) z := (hi.const_mul _).mul hG
    have hf := hd.hasFDerivAt
    convert hf using 1
    ext w
    rw [show F' z p w = gaussDD p.1 (z-p.2) v w from gaussDDlin_eval ..]
    have hpath : HasDerivAt (fun t : ℝ => z+t•w) w 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add z)
    have hf0 : HasFDerivAt (fun x => F x p) (fderiv ℝ (fun x => F x p) z) ((fun t : ℝ => z+t•w) 0) := by simpa using hf
    have hline := hf0.comp_hasDerivAt (0:ℝ) hpath
    have hline' := gaussLineD p.1 (z-p.2) v w 0
    simp only [id_eq,one_smul,zero_smul,add_zero] at hline hline'
    exact hline'.unique (by simpa [F,sub_add_eq_add_sub] using hline)
  have h := gaussianCompact_frechet (μ.restrict K) K' hcmp hK' hfinite F F' hF hF' hf x
  simp only [hrestrict] at h
  exact h
#print axioms gaussBallPotential_fderiv
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
theorem gauss_fderiv_apply_eq_line_deriv (f : GaussianE → ℝ) (x v : GaussianE)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x v = deriv (fun t : ℝ => f (x+t•v)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have hf0 : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x+t•v) 0) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt (0:ℝ) hpath).deriv.symm
theorem gaussSmearPotential_fderiv_apply {ι : Type*} [Fintype ι] (a b r : ℝ)
    (c v : ι → GaussianE) (x w : GaussianE) :
    fderiv ℝ (gaussSmearPotential a b r c v) x w =
      gaussSmearPotentialD a b r c v x w := by
  have hD : DifferentiableAt ℝ (gaussSmearPotential a b r c v) x := by
    unfold gaussSmearPotential
    exact DifferentiableAt.fun_sum (fun i _ => (gaussBallPotential_fderiv a b (c i) (v i) x r).differentiableAt)
  rw [gauss_fderiv_apply_eq_line_deriv _ _ _ hD]
  exact (gaussSmearPotential_first_line a b r c v x w).deriv
theorem gaussSmearPotential_memLp {ι : Type*} [Fintype ι] (a b r : ℝ)
    (ha : 0<a) (hab : a≤b) (c v : ι → GaussianE) (w : GaussianE) :
    MemLp (gaussSmearPotential a b r c v) 2 volume ∧
      MemLp (fun x => fderiv ℝ (gaussSmearPotential a b r c v) x w) 2 volume := by
  constructor
  · apply memLp_finset_sum
    intro i _
    exact (gaussBallPotential_memLp a b ha hab (c i) (v i) w r).1
  · simp_rw [gaussSmearPotential_fderiv_apply,gaussSmearPotentialD]
    apply memLp_finset_sum
    intro i _
    exact (gaussBallPotential_memLp a b ha hab (c i) (v i) w r).2
#print axioms gaussSmearPotential_fderiv_apply
#print axioms gaussSmearPotential_memLp
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Filter Set Metric
open scoped Topology
universe u
theorem gaussianCompact_contDiff_nat {Y E : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (μ : Measure Y) (K : Set Y) (hK : IsCompact K) (hKm : MeasurableSet K) (hfin : μ K ≠ ⊤)
    (n : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (F : E × Y → V), ContDiff ℝ (n : WithTop ℕ∞) F →
      ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ y in K, F (x,y) ∂μ) := by
  induction n with
  | zero =>
    intro V _ _ _ F hF
    simpa only [Nat.cast_zero,contDiff_zero] using
      gaussianCompact_continuous μ K hK hKm hfin (fun x y => F (x,y))
      (by simpa only [Nat.cast_zero,contDiff_zero,Prod.mk.eta] using hF)
  | succ n ih =>
    intro V _ _ _ F hF
    let L : E →L[ℝ] E×Y := ContinuousLinearMap.inl ℝ E Y
    let F' : E×Y → E →L[ℝ] V := fun p => (fderiv ℝ F p).comp L
    have hs : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ F) :=
      hF.fderiv_right (by norm_num [Nat.cast_succ])
    have hf' : ContDiff ℝ (n : WithTop ℕ∞) F' := by
      let K' : ((E×Y) →L[ℝ] V) →L[ℝ] E →L[ℝ] V :=
        (ContinuousLinearMap.compL ℝ E (E×Y) V).flip L
      exact K'.contDiff.comp hs
    have hfD (x : E) (y : Y) : HasFDerivAt (fun t => F (t,y)) (F' (x,y)) x :=
      ((hF.differentiable (by norm_num : (1 : WithTop ℕ∞) ≤ ↑(n+1)) (x,y)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x y))
    have hDeriv (x : E) : HasFDerivAt (fun t => ∫ y in K, F (t,y) ∂μ)
        (∫ y in K, F' (x,y) ∂μ) x :=
      gaussianCompact_frechet μ K hK hKm hfin (fun t y => F (t,y)) (fun t y => F' (t,y))
        (by simpa only [Prod.mk.eta] using hF.continuous)
        (by simpa only [Prod.mk.eta] using hf'.continuous) hfD x
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hDeriv x).differentiableAt, by simp, ?_⟩
    have hEq : fderiv ℝ (fun t => ∫ y in K, F (t,y) ∂μ) =
        (fun t => ∫ y in K, F' (t,y) ∂μ) := funext (fun x => (hDeriv x).fderiv)
    rw [hEq]
    exact @ih (E →L[ℝ] V) _ _ _ F' hf'
theorem gaussianCompact_contDiff_smooth {Y E V : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Y) (K : Set Y) (hK : IsCompact K) (hKm : MeasurableSet K) (hfin : μ K ≠ ⊤)
    (F : E × Y → V) (hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ y in K, F (x,y) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  exact gaussianCompact_contDiff_nat μ K hK hKm hfin n (V:=V) F (contDiff_infty.mp hF n)
#print axioms gaussianCompact_contDiff_smooth
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
abbrev GaussSmoothness := (↑(⊤ : ℕ∞) : WithTop ℕ∞)
theorem gaussBallPotential_smooth (a b : ℝ) (c v : GaussianE) (r : ℝ) :
    ContDiff ℝ GaussSmoothness (fun x => gaussBallPotential a b c v x r) := by
  let K := Ioc a b ×ˢ closedBall c r
  let K' := Icc a b ×ˢ closedBall c r
  let μ := (volume : Measure ℝ).prod (volume : Measure GaussianE)
  have hsub : K⊆K' := fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩
  have hm' : MeasurableSet K' := measurableSet_Icc.prod isClosed_closedBall.measurableSet
  have hc : IsCompact K' := isCompact_Icc.prod (isCompact_closedBall c r)
  have hf : μ.restrict K K' ≠ ⊤ := by
    rw [Measure.restrict_apply hm',inter_eq_right.mpr hsub]
    exact (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top).ne
  have hrestrict : (μ.restrict K).restrict K' = μ.restrict K := by
    rw [Measure.restrict_restrict hm',inter_eq_right.mpr hsub]
  let W := fun p : GaussianE × (ℝ × GaussianE) => p.1-p.2.2
  have hW : ContDiff ℝ GaussSmoothness W := by unfold W; fun_prop
  have hN : ContDiff ℝ GaussSmoothness (fun p => ‖W p‖^2) := (contDiff_norm_sq ℝ).comp hW
  have hI : ContDiff ℝ GaussSmoothness (fun p => ⟪W p,v⟫) := by
    have he : (fun p => ⟪W p,v⟫) = (((innerSL ℝ) v) ∘ W) := by
      funext p; exact real_inner_comm _ _
    rw [he]
    exact ((innerSL ℝ) v).contDiff.comp hW
  let F := fun p : GaussianE × (ℝ × GaussianE) => gaussD p.2.1 (p.1-p.2.2) v
  have hF : ContDiff ℝ GaussSmoothness F := by
    change ContDiff ℝ GaussSmoothness (fun p => (-2*p.2.1^2*⟪W p,v⟫)*Real.exp (-(p.2.1^2*‖W p‖^2)))
    exact (((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2)).mul hI)).mul
      (((contDiff_fst.comp contDiff_snd).pow 2).mul hN).neg.exp
  have h := gaussianCompact_contDiff_smooth (μ.restrict K) K' hc hm' hf F hF
  simp only [hrestrict] at h
  exact h
theorem gaussSmearPotential_smooth {ι : Type*} [Fintype ι] (a b r : ℝ) (c v : ι → GaussianE) :
    ContDiff ℝ GaussSmoothness (gaussSmearPotential a b r c v) := by
  unfold gaussSmearPotential
  exact ContDiff.sum (fun i _ => gaussBallPotential_smooth a b (c i) (v i) r)
#print axioms gaussSmearPotential_smooth
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
theorem gaussBallScalar_memLp (s : ℝ) (hs : 0<s) (c : GaussianE) (r : ℝ) :
    MemLp (fun x => gaussBallScalar s c x r) 2 volume := by
  let S := closedBall c r
  have hsM : MeasurableSet S := isClosed_closedBall.measurableSet
  have hsC : IsCompact S := isCompact_closedBall _ _
  have hfinite : (volume : Measure GaussianE) S < ⊤ := measure_closedBall_lt_top
  have hc : Continuous (fun x => gaussBallScalar s c x r) := by
    apply gaussianCompact_continuous volume S hsC hsM hfinite.ne (fun x y => gaussK s (x-y))
    unfold gaussK; fun_prop
  let B := (volume : Measure GaussianE).real S
  apply gauss_memLp_of_far_bound _ hc (q:=s^2/4) (B:=B) (R:=2*(‖c‖+r)) (by positivity) ENNReal.toReal_nonneg 0
  intro x hx
  have hdec : ‖gaussBallScalar s c x r‖ ≤ Real.exp (-(s^2/4)*‖x‖^2)*B := by
    apply norm_setIntegral_le_of_norm_le_const_ae hfinite
    apply (ae_restrict_mem hsM).mono
    intro y hy
    have hyr : ‖y-c‖≤r := hy
    have hy0 : ‖y‖≤‖c‖+r := by
      calc
        _ = ‖(y-c)+c‖ := by rw [sub_add_cancel]
        _ ≤ ‖y-c‖+‖c‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hx0 : ‖x‖≤‖x-y‖+‖y‖ := by simpa using norm_add_le (x-y) y
    have hlo : ‖x‖/2≤‖x-y‖ := by linarith
    unfold gaussK
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hh : s^2*(‖x‖/2)^2 ≤ s^2*‖x-y‖^2 := by gcongr
    nlinarith
  apply hdec.trans
  rw [pow_zero]
  have hpos : 0 ≤ B*Real.exp (-(s^2/4)*‖x‖^2) := by unfold B; positivity
  nlinarith
theorem gaussSmearFlux_memLp {ι : Type*} [Fintype ι] (a b r : ℝ)
    (ha : 0<a) (hb : 0<b) (c v : ι → GaussianE) :
    MemLp (gaussSmearFlux a b r c v) 2 volume := by
  apply memLp_finset_sum
  intro i _
  exact ((((gaussBallScalar_memLp b hb (c i) r).const_smul (-2*b^3)).add
    ((gaussBallScalar_memLp a ha (c i) r).const_smul (2*a^3)))).continuousLinearMap_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (v i))
#print axioms gaussSmearFlux_memLp
end SignedTFIM

