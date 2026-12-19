import SemidiskNormalization
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped ContDiff Topology

def angularMoment (U : Point→ℝ) (r : ℝ) : ℝ :=
  ∫ θ in Ioo (0:ℝ) Real.pi, U (r*Real.cos θ,r*Real.sin θ)*Real.sin θ

def semidiskExtended (k j : ℝ) (z : Point) : ℝ :=
  (domain (j/k)).indicator (fun p=>mode k p/normFactor k j) z

theorem sharp_overlap_polar {U : Point→ℝ} (hU : Continuous U)
    {k j : ℝ} (hk : 0<k) (hj : 0<j) (hm : normFactor k j≠0) :
    (∫ z,U z*semidiskExtended k j z) =
       (∫ r in Ioo (0:ℝ) (j/k),r*j1 (k*r)*angularMoment U r)/normFactor k j := by
  classical
  let S := Ioo (0:ℝ) (j/k) ×ˢ Ioo (0:ℝ) Real.pi
  have HS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hST : S⊆polarCoord.target :=
    fun p hp => ⟨hp.1.1,⟨(neg_lt_zero.mpr Real.pi_pos).trans hp.2.1,hp.2.2⟩⟩
  let G (p : Point) := p.1*j1 (k*p.1)*(U (p.1*Real.cos p.2,p.1*Real.sin p.2)*Real.sin p.2)
  have hInd : (∫ z,U z*semidiskExtended k j z) =
      ∫ z,(domain (j/k)).indicator (fun p=>U p*mode k p/normFactor k j) z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z∈domain (j/k)
    · simp only [semidiskExtended,indicator_of_mem h,mul_div_assoc]
    · simp [semidiskExtended,indicator_of_notMem h]
  rw [hInd,← integral_comp_polarCoord_symm]
  have hG : (∫ p in polarCoord.target,p.1 • (domain (j/k)).indicator
      (fun z=>U z*mode k z/normFactor k j) (polarCoord.symm p)) =
        ∫ p in polarCoord.target,S.indicator (fun q=>G q/normFactor k j) p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    dsimp only
    by_cases h : p∈S
    · rw [indicator_of_mem ((polar_domain_condition hp).mpr h),indicator_of_mem h]
      change p.1 * (U (p.1*Real.cos p.2,p.1*Real.sin p.2)*
        mode k (p.1*Real.cos p.2,p.1*Real.sin p.2)/normFactor k j) = _
      rw [polar_mode hp.1]
      unfold G
      ring
    · rw [indicator_of_notMem (fun hz=>(h ((polar_domain_condition hp).mp hz))),indicator_of_notMem h]
      simp
  rw [hG,integral_indicator HS,Measure.restrict_restrict HS,inter_eq_left.mpr hST,integral_div]
  apply congrArg (fun a : ℝ=>a/normFactor k j)
  have contG : Continuous G := by
    have hj1 : Continuous (fun p : Point=>j1 (k*p.1)) :=
      j1_smooth.continuous.comp (continuous_const.mul continuous_fst)
    have hx : Continuous (fun p : Point=>(p.1*Real.cos p.2,p.1*Real.sin p.2)) := by fun_prop
    exact (continuous_fst.mul hj1).mul ((hU.comp hx).mul (Real.continuous_sin.comp continuous_snd))
  change (∫ p in S,G p ∂(volume.prod volume)) = _
  have hCompact : IsCompact (Icc (0:ℝ) (j/k) ×ˢ Icc (0:ℝ) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hInt : IntegrableOn G S (volume.prod volume) :=
    (contG.continuousOn.integrableOn_compact hCompact).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_prod G hInt]
  apply integral_congr_ae
  filter_upwards with r
  dsimp [G,angularMoment]
  rw [integral_const_mul]

#print axioms sharp_overlap_polar
end SemidiskModel
