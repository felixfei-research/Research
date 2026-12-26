import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import KleinGordonActualSectorGrowth

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1900000

noncomputable def rayLaplaceIntegrand (U : ℂ→Wiener) (p z : ℂ) (t : ℝ) : Wiener :=
  Complex.exp (-z*((t:ℂ)*p)) • (p • U ((t:ℂ)*p))

noncomputable def actualBorelLaplaceRay (U : ℂ→Wiener) (p z : ℂ) : Wiener :=
  ∫ t in Ioi (0:ℝ),rayLaplaceIntegrand U p z t

/-- The actual directional Bochner-Laplace integrals exist, and the
omitted tail admits the uniform exponential estimate needed at a
truncated contour. This is not yet identification with inner solutions. -/
theorem actual_borel_laplace_tail (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (η : ℝ) (hη : 0<η) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∃ B ν : ℝ,0<B ∧ 0<ν ∧ ∀ p z : ℂ,‖p‖=1 → η≤|p.im| → ν<(z*p).re →
      IntegrableOn (rayLaplaceIntegrand U p z) (Ioi (0:ℝ)) ∧
      ∀ T : ℝ,0≤T →
        ‖∫ t in Ioi T,rayLaplaceIntegrand U p z t‖≤
          B*Real.exp (-( (z*p).re-ν)*T)/((z*p).re-ν) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  obtain ⟨B,ν,hB,hν,hgrowth⟩ := actual_sector_exponential_growth c C q hc3 hC hq hc η hη
  refine ⟨B,ν,hB,hν,?_⟩
  intro p z hp hpi hz
  let a := (z*p).re-ν
  have ha : 0<a := sub_pos.mpr hz
  let f := rayLaplaceIntegrand U p z
  let g : ℝ→ℝ := fun t=>B*Real.exp (-a*t)
  have hpim : p.im≠0 := by intro h;rw [h,abs_zero] at hpi;linarith
  have hfc : ContinuousOn f (Ioi 0) := by
    intro t ht
    have htim : (((t:ℂ)*p):ℂ).im≠0 := by
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero ht.ne' hpim
    have hU : ContinuousAt U ((t:ℂ)*p) :=
      (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ (Or.inl htim)).continuousAt
    have hcomp : Continuous (fun t:ℝ=>(t:ℂ)*p) := Complex.continuous_ofReal.mul continuous_const
    have hUc : ContinuousAt (fun t:ℝ=>U ((t:ℂ)*p)) t :=
      ContinuousAt.comp (f:=fun t:ℝ=>(t:ℂ)*p) (g:=U) (x:=t) hU hcomp.continuousAt
    have he : Continuous (fun t:ℝ=>Complex.exp (-z*((t:ℂ)*p))) := Complex.continuous_exp.comp (continuous_const.mul hcomp)
    exact (he.continuousAt.smul (continuousAt_const.smul hUc)).continuousWithinAt
  have hfbound : ∀ t∈Ioi (0:ℝ),‖f t‖≤g t := by
    intro t ht
    change ‖Complex.exp (-z*((t:ℂ)*p)) • (p • U ((t:ℂ)*p))‖≤_
    rw [norm_smul,norm_smul,hp,one_mul,Complex.norm_exp]
    have he : (-z*((t:ℂ)*p)).re=-(z*p).re*t := by rw [show -z*((t:ℂ)*p)= -(z*p)*(t:ℂ) by ring,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hgrowth p hp hpi t ht).1 (Real.exp_nonneg _)).trans_eq ?_
    unfold g a
    rw [←mul_assoc,mul_comm (Real.exp _) B,mul_assoc,←Real.exp_add]
    congr 2
    ring
  have hgi (T : ℝ) : IntegrableOn g (Ioi T) :=
    (integrableOn_exp_mul_Ioi (a:= -a) (by linarith) T).const_mul _
  have hfInt : IntegrableOn f (Ioi (0:ℝ)) := by
    apply (hgi 0).mono' (hfc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact hfbound t ht
  refine ⟨hfInt,?_⟩
  intro T hT
  have hsubset : Ioi T⊆Ioi (0:ℝ) := fun t ht=>hT.trans_lt ht
  have hfI := hfInt.mono_set hsubset
  have hF : ∀ᵐ t ∂volume.restrict (Ioi T),‖f t‖≤g t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=T))] with t ht
    exact hfbound t (hsubset ht)
  calc
    _ ≤ ∫ t in Ioi T,‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T,g t := integral_mono_ae hfI.norm (hgi T) hF
    _ = _ := by
      unfold g
      rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -a<0)]
      change B*(-Real.exp (-a*T)/(-a))= B*Real.exp (-a*T)/a
      field_simp [ha.ne']

end KGActual
#print axioms KGActual.actual_borel_laplace_tail
