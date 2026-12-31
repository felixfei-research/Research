import BaurActualPlaneZeroExtension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Actual distributional directional derivatives of the planar zero
extensions. No Rademacher import or assumption is required: the three
possible singular circles have zero planar Haar measure, and the
difference-quotient integration by parts follows directly from
translation invariance and dominated convergence. The smooth-domain
identification with the closure of compactly supported smooth functions
is a separate standard Sobolev theorem. -/
set_option maxHeartbeats 9000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology ComplexConjugate
namespace BaurAnnulus

theorem actual_explicit_annulus_open (B:ℝ):IsOpen (actualExplicitAnnulus B):=by
  change IsOpen ((fun z:ℂ=>‖z‖) ⁻¹' Ioo (actualRadius B a) (actualRadius B b))
  exact isOpen_Ioo.preimage continuous_norm

theorem actual_plane_zero_extension_eventuallyEq_inside (B:ℝ) (hB:0<B) (m:ℕ)
    (z:ℂ) (hz:z∈actualExplicitAnnulus B):
    actualPlaneZeroExtension B m=ᶠ[𝓝 z] actualExplicitPlaneMode B m:=by
  filter_upwards [(actual_explicit_annulus_open B).mem_nhds hz] with w hw
  exact actual_plane_zero_extension_inside B hB m w hw

theorem actual_plane_zero_extension_fderiv_inside (B:ℝ) (hB:0<B) (m:ℕ)
    (z:ℂ) (hz:z∈actualExplicitAnnulus B):
    fderiv ℝ (actualPlaneZeroExtension B m) z=fderiv ℝ (actualExplicitPlaneMode B m) z:=
  (actual_plane_zero_extension_eventuallyEq_inside B hB m z hz).fderiv_eq

theorem actual_plane_zero_extension_differentiable_ae (B:ℝ) (hB:0<B) (m:ℕ):
    ∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ (actualPlaneZeroExtension B m) z:=by
  filter_upwards [actual_plane_norm_seam_null (actualRadius B a),
    actual_plane_norm_seam_null (actualRadius B 1),
    actual_plane_norm_seam_null (actualRadius B b)] with z ha hs hb
  by_cases hz:z∈actualExplicitAnnulus B
  · have hr:‖z‖∈Ioo (actualRadius B a) (actualRadius B b):=hz
    have hp:0<‖z‖:=(actual_radius_positive B a hB a_pos).trans hr.1
    have hder:DifferentiableAt ℝ (actualExplicitPlaneMode B m) z:=
      actual_plane_mode_differentiable m _ z (norm_pos_iff.mp hp)
        ((actual_explicit_radial_derivative B hB m ‖z‖ hr hs).ofReal_comp).differentiableAt
    exact hder.congr_of_eventuallyEq (actual_plane_zero_extension_eventuallyEq_inside B hB m z hz)
  · have hn:¬‖z‖∈Ioo (actualRadius B a) (actualRadius B b):=hz
    simp only [mem_Ioo,not_and_or,not_lt] at hn
    rcases hn with ha'|hb'
    · have hlt:‖z‖<actualRadius B a:=lt_of_le_of_ne ha' ha
      have he:actualPlaneZeroExtension B m=ᶠ[𝓝 z] (0:ℂ→ℂ):=by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
        exact actual_plane_zero_extension_outside B hB m w (fun h=> (not_lt_of_ge hw.le) h.1)
      exact (differentiableAt_const (𝕜:=ℝ) (c:=(0:ℂ))).congr_of_eventuallyEq he
    · have hlt:actualRadius B b<‖z‖:=lt_of_le_of_ne hb' hb.symm
      have he:actualPlaneZeroExtension B m=ᶠ[𝓝 z] (0:ℂ→ℂ):=by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with w hw
        exact actual_plane_zero_extension_outside B hB m w (fun h=> (not_lt_of_ge hw.le) h.2)
      exact (differentiableAt_const (𝕜:=ℝ) (c:=(0:ℂ))).congr_of_eventuallyEq he

theorem actual_lipschitz_compact_fderiv_memLp (u:ℂ→ℂ) (K:ℝ≥0)
    (hu:LipschitzWith K u) (hc:HasCompactSupport u) (v:ℂ):
    MemLp (fun z=>fderiv ℝ u z v) 2 volume:=by
  apply (hc.fderiv_apply ℝ v).memLp_of_bound
    (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable ((K:ℝ)*‖v‖)
  apply ae_of_all _
  intro z
  calc
    _≤‖fderiv ℝ u z‖*‖v‖:=(fderiv ℝ u z).le_opNorm v
    _≤(K:ℝ)*‖v‖:=mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _)

theorem actual_lipschitz_diffquot_integral_limit {f g:ℂ→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (hg:Integrable g volume) (v:ℂ):
    Tendsto (fun t:ℝ=>∫ z:ℂ,(t⁻¹ • (f (z+t • v)-f z))*g z) (𝓝[>] 0)
      (𝓝 (∫ z:ℂ,(fderiv ℝ f z v)*g z)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun z:ℂ=>((K:ℝ)*‖v‖)*‖g z‖)
  · filter_upwards with t
    have hcont:Continuous (fun z:ℂ=>t⁻¹ • (f (z+t • v)-f z)):=
      ((hf.continuous.comp (continuous_add_right _)).sub hf.continuous).const_smul _
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    apply ae_of_all _
    intro z
    calc
      _=(t⁻¹*‖f (z+t • v)-f z‖)*‖g z‖:=by simp [norm_mul,ht.le]
      _≤(t⁻¹*((K:ℝ)*‖(z+t • v)-z‖))*‖g z‖:=by
        gcongr
        exact LipschitzWith.norm_sub_le hf (z+t • v) z
      _=((K:ℝ)*‖v‖)*‖g z‖:=by simp [field,abs_of_nonneg ht.le]
  · exact hg.norm.const_mul _
  · filter_upwards [hd] with z hz
    exact (hz.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.mul tendsto_const_nhds

theorem actual_lipschitz_compact_diffquot_translation {f g:ℂ→ℝ} {K L:ℝ≥0}
    (hf:LipschitzWith K f) (hg:LipschitzWith L g)
    (hfc:HasCompactSupport f) (hgc:HasCompactSupport g) (v:ℂ) (t:ℝ):
    (∫ z:ℂ,(t⁻¹ • (f (z+t • v)-f z))*g z)=
      ∫ z:ℂ,(t⁻¹ • (g (z+t • (-v))-g z))*f z:=by
  have hfg:Integrable (fun z=>f z*g z) volume:=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hfg':Integrable (fun z=>f z*g (z+t • (-v))) volume:=
    (hf.continuous.mul (hg.continuous.comp (continuous_add_right _))).integrable_of_hasCompactSupport hfc.mul_right
  have hfg'':Integrable (fun z=>f (z+t • v)*g z) volume:=
    ((hf.continuous.comp (continuous_add_right _)).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hT:(∫ z:ℂ,f (z+t • v)*g z)=∫ z:ℂ,f z*g (z+t • (-v)):=by
    rw [←integral_add_right_eq_self _ (t • (-v))]
    simp
  simp only [smul_eq_mul]
  calc
    _=t⁻¹*((∫ z:ℂ,f (z+t • v)*g z)-(∫ z:ℂ,f z*g z)):=by
      simp_rw [mul_assoc,sub_mul]
      rw [integral_const_mul,integral_sub hfg'' hfg]
    _=t⁻¹*((∫ z:ℂ,f z*g (z+t • (-v)))-(∫ z:ℂ,f z*g z)):=by rw [hT]
    _=∫ z:ℂ,(t⁻¹*(g (z+t • (-v))-g z))*f z:=by
      simp_rw [show ∀ z:ℂ,(t⁻¹*(g (z+t • (-v))-g z))*f z=t⁻¹*(f z*g (z+t • (-v))-f z*g z) from fun z=>by ring]
      rw [integral_const_mul,integral_sub hfg' hfg]

theorem actual_lipschitz_compact_weak_IBP {f g:ℂ→ℝ} {K L:ℝ≥0}
    (hf:LipschitzWith K f) (hg:LipschitzWith L g)
    (hfc:HasCompactSupport f) (hgc:HasCompactSupport g)
    (hdf:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z)
    (hdg:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ g z) (v:ℂ):
    (∫ z:ℂ,(fderiv ℝ f z v)*g z)=-(∫ z:ℂ,f z*(fderiv ℝ g z v)):=by
  have A:=actual_lipschitz_diffquot_integral_limit hf hdf
    (hg.continuous.integrable_of_hasCompactSupport hgc) v
  have B:=actual_lipschitz_diffquot_integral_limit hg hdg
    (hf.continuous.integrable_of_hasCompactSupport hfc) (-v)
  have hEq:(∫ z:ℂ,(fderiv ℝ f z v)*g z)=∫ z:ℂ,(fderiv ℝ g z (-v))*f z:=
    tendsto_nhds_unique (by simpa only [actual_lipschitz_compact_diffquot_translation hf hg hfc hgc v] using A) B
  rw [hEq,←integral_neg]
  apply integral_congr_ae
  apply ae_of_all _
  intro z
  simp only [map_neg]
  ring

theorem actual_lipschitz_compact_projection_weak_IBP (u:ℂ→ℂ) (K:ℝ≥0)
    (hu:LipschitzWith K u) (hc:HasCompactSupport u)
    (hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ u z)
    (P:ℂ→L[ℝ]ℝ) (v:ℂ) (φ:ℂ→ℝ) (hφ:ContDiff ℝ 1 φ) (hφc:HasCompactSupport φ):
    (∫ z:ℂ,P (fderiv ℝ u z v)*φ z)=-(∫ z:ℂ,P (u z)*(fderiv ℝ φ z v)):=by
  let f:ℂ→ℝ:=P ∘ u
  have hf:LipschitzWith (‖P‖₊*K) f:=P.lipschitz.comp hu
  have hs:Function.support f⊆Function.support u:=by
    intro z hz
    by_contra h
    exact hz (by simp [f,Function.notMem_support.mp h])
  have hfc:HasCompactSupport f:=hc.of_isClosed_subset isClosed_closure (closure_mono hs)
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ le_rfl
  have hdf:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z:=hd.mono
    (fun z hz=>P.differentiableAt.comp z hz)
  have hdφ:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ φ z:=ae_of_all _ (fun z=>(hφ.differentiable le_rfl) z)
  have hI:=actual_lipschitz_compact_weak_IBP hf hL hfc hφc hdf hdφ v
  have hder:(fun z:ℂ=>fderiv ℝ f z v)=ᵐ[volume](fun z=>P (fderiv ℝ u z v)):=by
    filter_upwards [hd] with z hz
    change (fderiv ℝ (P ∘ u) z) v=_
    rw [fderiv_comp z P.differentiableAt hz,P.fderiv]
    rfl
  change (∫ z:ℂ,P (fderiv ℝ u z v)*φ z)=-(∫ z:ℂ,f z*(fderiv ℝ φ z v))
  rw [←hI]
  apply integral_congr_ae
  filter_upwards [hder] with z hz
  rw [hz]

/-- Genuine global L² weak gradient of a zero extension, tested against
all real C¹ compactly supported functions and real linear components.
This does not assume a spectral operator or its min–max theorem. -/
def ActualZeroExtensionWeakH1 (Ω:Set ℂ) (u:ℂ→ℂ):Prop:=
  (∀ z∉Ω,u z=0) ∧ MemLp u 2 volume ∧
  (∀ v:ℂ,MemLp (fun z=>fderiv ℝ u z v) 2 volume) ∧
  (∀ (P:ℂ→L[ℝ]ℝ) (v:ℂ) (φ:ℂ→ℝ),ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∫ z:ℂ,P (fderiv ℝ u z v)*φ z)=-(∫ z:ℂ,P (u z)*(fderiv ℝ φ z v)))

theorem actual_explicit_modes_zero_extension_weak_H1 (B:ℝ) (hB:0<B) (m:ℕ):
    ActualZeroExtensionWeakH1 (actualExplicitAnnulus B) (actualPlaneZeroExtension B m):=by
  obtain ⟨K,hK⟩:=actual_plane_zero_extension_lipschitz B hB m
  have hc:=actual_plane_zero_extension_compact_support B hB m
  have hd:=actual_plane_zero_extension_differentiable_ae B hB m
  exact ⟨actual_plane_zero_extension_outside B hB m,
    hK.continuous.memLp_of_hasCompactSupport hc,
    actual_lipschitz_compact_fderiv_memLp _ K hK hc,
    actual_lipschitz_compact_projection_weak_IBP _ K hK hc hd⟩

#print axioms BaurAnnulus.actual_explicit_annulus_open
#print axioms BaurAnnulus.actual_plane_zero_extension_eventuallyEq_inside
#print axioms BaurAnnulus.actual_plane_zero_extension_fderiv_inside
#print axioms BaurAnnulus.actual_plane_zero_extension_differentiable_ae
#print axioms BaurAnnulus.actual_lipschitz_compact_fderiv_memLp
#print axioms BaurAnnulus.actual_lipschitz_diffquot_integral_limit
#print axioms BaurAnnulus.actual_lipschitz_compact_diffquot_translation
#print axioms BaurAnnulus.actual_lipschitz_compact_weak_IBP
#print axioms BaurAnnulus.actual_lipschitz_compact_projection_weak_IBP
#print axioms BaurAnnulus.actual_explicit_modes_zero_extension_weak_H1
end BaurAnnulus
