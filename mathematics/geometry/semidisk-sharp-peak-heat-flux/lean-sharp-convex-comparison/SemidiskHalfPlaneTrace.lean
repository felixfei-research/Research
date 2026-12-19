import SemidiskSharpOverlap
import Mathlib.Analysis.Analytic.Uniqueness
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology

structure CartesianTest where
  test : Point→ℝ
  dx : Point→ℝ
  dy : Point→ℝ
  dxx : Point→ℝ
  dyy : Point→ℝ
  R : ℝ
  rad : 0<R
  regularX : Continuous dxx
  regularY : Continuous dyy
  xLeft : ∀ y,dx (-R,y)=0
  xRight : ∀ y,dx (R,y)=0
  yTop : ∀ x,dy (x,R)=0
  testTop : ∀ x,test (x,R)=0
  outsideX : ∀ p, p.1∉Icc (-R) R → dxx p=0
  outsideY : ∀ p, R<p.2 → dyy p=0
  derivXX : ∀ x y,HasDerivAt (fun r=>dx (r,y)) (dxx (x,y)) x
  derivY : ∀ x y,HasDerivAt (fun r=>test (x,r)) (dy (x,y)) y
  derivYY : ∀ x y,HasDerivAt (fun r=>dy (x,r)) (dyy (x,y)) y
  intLiftX : Integrable (fun p=> max p.2 0*dxx p) (volume.prod volume)
  intLiftY : Integrable (fun p=> max p.2 0*dyy p) (volume.prod volume)

def CartesianTest.laplacian (φ : CartesianTest) (p : Point) := φ.dxx p+φ.dyy p

theorem positive_half_plane_source (φ : CartesianTest) :
    (∫ p,max p.2 0*φ.laplacian p ∂(volume.prod volume)) = ∫ x,φ.test (x,0) := by
  have hX (y : ℝ) : (∫ x,max y 0*φ.dxx (x,y))=0 := by
    rw [integral_const_mul]
    have hi : (∫ x,φ.dxx (x,y)) = ∫ x in (-φ.R)..φ.R,φ.dxx (x,y) := by
      rw [intervalIntegral.integral_of_le (by linarith [φ.rad] : -φ.R≤φ.R),restrict_Ioc_eq_restrict_Icc,
        ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x∈Icc (-φ.R) φ.R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,φ.outsideX _ hx]
    have hcX : Continuous (fun x=>φ.dxx (x,y)) := φ.regularX.comp (continuous_id.prodMk continuous_const)
    rw [hi,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>φ.derivXX x y)
      (hcX.intervalIntegrable _ _),φ.xRight,φ.xLeft,sub_self,mul_zero]
  have hY x : (∫ y,max y 0*φ.dyy (x,y))=φ.test (x,0) := by
    have hEq : (∫ y,max y 0*φ.dyy (x,y))=∫ y in (0:ℝ)..φ.R,y*φ.dyy (x,y) := by
      rw [intervalIntegral.integral_of_le φ.rad.le,← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with y
      by_cases h : y∈Ioc 0 φ.R
      · rw [indicator_of_mem h,max_eq_left h.1.le]
      · rw [indicator_of_notMem h]
        by_cases hy : 0<y
        · have hg : φ.R<y := lt_of_not_ge (fun hv=> h ⟨hy,hv⟩)
          rw [φ.outsideY _ hg,mul_zero]
        · rw [max_eq_right (le_of_not_gt hy),zero_mul]
    have hd (y : ℝ) : HasDerivAt (fun t=>t*φ.dy (x,t)-φ.test (x,t)) (y*φ.dyy (x,y)) y := by
      convert (((hasDerivAt_id y).mul (φ.derivYY x y)).sub (φ.derivY x y)) using 1
      simp only [id_eq,one_mul]
      ring
    have hcY : Continuous (fun y=>y*φ.dyy (x,y)) :=
      continuous_id.mul (φ.regularY.comp (continuous_const.prodMk continuous_id))
    rw [hEq,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>hd y)
      (hcY.intervalIntegrable _ _),φ.yTop,φ.testTop]
    ring
  simp only [CartesianTest.laplacian,mul_add]
  rw [integral_add φ.intLiftX φ.intLiftY]
  have hI : (∫ p,max p.2 0*φ.dxx p ∂(volume.prod volume)) = 0 := by
    let f : Point→ℝ := fun p=>max p.2 0*φ.dxx p
    change (∫ p,f p ∂(volume.prod volume))=0
    rw [← integral_prod_swap f]
    change (∫ z,(f ∘ Prod.swap) z ∂(volume.prod volume))=0
    rw [integral_prod _ (show Integrable (f ∘ Prod.swap) (volume.prod volume) from φ.intLiftX.swap)]
    simp [f,hX]
  rw [hI,zero_add,integral_prod _ φ.intLiftY]
  exact integral_congr_ae (ae_of_all _ hY)

def IsWeakHarmonic (w : Point→ℝ) : Prop :=
  ∀ φ : CartesianTest,(∫ p,w p*φ.laplacian p ∂(volume.prod volume))=0

/-- Conditional on the independent Weyl regularity theorem for distributional
harmonic functions. The distribution created by y₊ is derived, and analytic
uniqueness, not a supplied boundary-shape conclusion, identifies the limit. -/
theorem identify_half_plane_blowup
    (W : Point→ℝ) (hW : Continuous W) (g : ℝ) (hZero : ∀ p : Point,p.2<0 → W p=0)
    (hEq : ∀ φ : CartesianTest,
      (∫ p,W p*φ.laplacian p ∂(volume.prod volume))=g*(∫ x,φ.test (x,0)))
    (hInt : ∀ φ : CartesianTest,Integrable (fun p=>W p*φ.laplacian p) (volume.prod volume))
    (weyl : ∀ w : Point→ℝ, Continuous w → IsWeakHarmonic w → AnalyticOnNhd ℝ w univ) :
    W = fun p=>g*max p.2 0 := by
  let D (p : Point) := W p-g*max p.2 0
  have hD : Continuous D := hW.sub (continuous_const.mul (continuous_snd.max continuous_const))
  have hdh : IsWeakHarmonic D := by
    intro φ
    have hk : Integrable (fun p=>max p.2 0*φ.laplacian p) (volume.prod volume) := by
      simpa only [CartesianTest.laplacian,mul_add] using φ.intLiftX.add φ.intLiftY
    have HH (p : Point) : D p*φ.laplacian p = W p*φ.laplacian p - g*(max p.2 0*φ.laplacian p) := by
      unfold D; ring
    simp_rw [HH]
    rw [integral_sub (hInt φ) (hk.const_mul g),integral_const_mul,hEq φ,positive_half_plane_source,
      sub_self]
  have hAnal := weyl D hD hdh
  have hLoc : D =ᶠ[𝓝 ((0:ℝ),-1)] (fun _=>0) := by
    have hneg : ∀ᶠ p : Point in 𝓝 ((0:ℝ),-1),p.2<0 := continuous_snd.continuousAt
      (Iio_mem_nhds (by norm_num : (-1:ℝ)<0))
    filter_upwards [hneg] with p hp
    simp [D,hZero p hp,max_eq_right hp.le]
  have hAll : D = fun _=>0 := hAnal.eq_of_eventuallyEq analyticOnNhd_const hLoc
  funext p
  exact sub_eq_zero.1 (congrFun hAll p)

#print axioms positive_half_plane_source
#print axioms identify_half_plane_blowup
end SemidiskModel
