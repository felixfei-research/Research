import LiebActualH1BosonHilbertSubspace

/-! Radial normalization between the manuscript's unit-L² sphere
and the unit sphere for the genuine Sobolev Hilbert norm. No
division by a zero wave class is possible by weak graph locality. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2048
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "Z" => ActualH1Ambient (m+1) d V
local notation "M" => actualBosonHilbertSubspace (m:=m) (s:=s) (K:=K)
local notation "S" => ActualBosonState m d s K

def actualBosonUnnormalizedHilbert {Ω:Set E} (p:S Ω) : M Ω :=
  ⟨actualH1HilbertEquiv.symm p.1,by
    change actualH1HilbertEquiv (actualH1HilbertEquiv.symm p.1)∈actualBosonLinearSubmodule Ω
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (actual_boson_linear_submodule_member Ω p.1).mpr ⟨p.2.1,p.2.2.2⟩⟩

theorem actual_boson_state_L2_norm {Ω:Set E} (p:S Ω) : ‖p.1.1‖=1 := by
  have h := actual_L2_class_norm_squared volume p.1.1
  rw [p.2.2.1] at h
  nlinarith only [h,norm_nonneg p.1.1]

theorem actual_boson_unnormalized_Hilbert_nonzero {Ω:Set E} (p:S Ω) : actualBosonUnnormalizedHilbert p≠0 := by
  intro h
  have he: actualH1HilbertEquiv.symm p.1=0 := congrArg Subtype.val h
  have h0: p.1=0 := by
    apply actualH1HilbertEquiv.symm.injective
    rw [he,map_zero]
  have hn:=actual_boson_state_L2_norm p
  rw [h0] at hn
  norm_num at hn

theorem actual_boson_unnormalized_Hilbert_continuous {Ω:Set E} :
    Continuous (fun p:S Ω=>actualBosonUnnormalizedHilbert p) := by
  apply Continuous.subtype_mk
  exact actualH1HilbertEquiv.symm.continuous.comp continuous_subtype_val

def actualBosonNormalizedClass {Ω:Set E} (z:M Ω) (hz:z≠0) : S Ω := by
  let a : Z:=actualBosonHilbertClass z
  let c:=‖a.1‖⁻¹
  have ha:=actual_boson_Hilbert_class_mem z
  have h0:=actual_boson_Hilbert_nonzero_value z hz
  refine ⟨c • a,?_,?_,?_⟩
  · change c • a∈actualH1ZeroSubmodule (actualPhysicalProductDomain (m+1) Ω)
    exact Submodule.smul_mem _ _ ha.1
  · change (∫ x,‖(c • a.1) x‖^2)=1
    rw [←actual_L2_class_norm_squared volume (c • a.1),norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    change (‖a.1‖⁻¹ * ‖a.1‖)^2=1
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0),one_pow]
  · exact actual_symmetric_class_scale c a.1 ha.2

theorem actual_boson_normalized_class_continuous {Ω:Set E} {A:Type*} [TopologicalSpace A]
    (g:A→M Ω) (hg:Continuous g) (h0:∀ a,g a≠0) :
    Continuous (fun a=>actualBosonNormalizedClass (g a) (h0 a)) := by
  apply Continuous.subtype_mk
  let z (a:A):Z:=actualBosonHilbertClass (g a)
  have hz:Continuous z := actualH1HilbertEquiv.continuous.comp (continuous_subtype_val.comp hg)
  have hc:Continuous (fun a=>‖(z a).1‖⁻¹) := (continuous_fst.comp hz).norm.inv₀ (fun a=>norm_ne_zero_iff.mpr
    (actual_boson_Hilbert_nonzero_value (g a) (h0 a)))
  exact hc.smul hz

theorem actual_boson_normalized_class_recovers {Ω:Set E} (p:S Ω) :
    actualBosonNormalizedClass (actualBosonUnnormalizedHilbert p) (actual_boson_unnormalized_Hilbert_nonzero p)=p := by
  apply Subtype.ext
  have h:actualBosonHilbertClass (actualBosonUnnormalizedHilbert p)=p.1 := actualH1HilbertEquiv.apply_symm_apply _
  change ‖(actualBosonHilbertClass (actualBosonUnnormalizedHilbert p)).1‖⁻¹ •
    actualBosonHilbertClass (actualBosonUnnormalizedHilbert p)=_
  rw [h,actual_boson_state_L2_norm p,inv_one,one_smul]

theorem actual_boson_normalized_class_positive_scaling {Ω:Set E} (z:M Ω) (hz:z≠0) (c:ℝ) (hc:0<c) :
    actualBosonNormalizedClass (c • z) (smul_ne_zero hc.ne' hz)=actualBosonNormalizedClass z hz := by
  apply Subtype.ext
  have he:actualBosonHilbertClass (c • z)=c • actualBosonHilbertClass z := map_smul actualH1HilbertEquiv c z.1
  change ‖(actualBosonHilbertClass (c • z)).1‖⁻¹ • actualBosonHilbertClass (c • z)=
    ‖(actualBosonHilbertClass z).1‖⁻¹ • actualBosonHilbertClass z
  rw [he]
  change ‖c • (actualBosonHilbertClass z).1‖⁻¹ • (c • actualBosonHilbertClass z)=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul]
  have hnorm:=norm_ne_zero_iff.mpr (actual_boson_Hilbert_nonzero_value z hz)
  congr 1
  field_simp [hc.ne',hnorm]

#print axioms actual_boson_state_L2_norm
#print axioms actual_boson_unnormalized_Hilbert_nonzero
#print axioms actual_boson_unnormalized_Hilbert_continuous
#print axioms actual_boson_normalized_class_continuous
#print axioms actual_boson_normalized_class_recovers
#print axioms actual_boson_normalized_class_positive_scaling
end LiebFiniteSpinSewing
