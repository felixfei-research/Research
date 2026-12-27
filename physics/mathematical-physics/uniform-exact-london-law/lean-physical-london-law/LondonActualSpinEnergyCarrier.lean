import LondonActualCompactSpinEnergyForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable {A:(S→Fin 2)→(S→Fin 2)→ℂ}{c:ℂ}
variable {μ:Measure LondonSpace}[IsAddHaarMeasure μ]
variable {hDim:finrank ℝ LondonSpace=3}{b:OrthonormalBasis (Fin 3) ℝ LondonSpace}{y:S→LondonSpace}

theorem londonSpinCoreForm_definite (f:LondonCompactSpinCore A c):
    0≤(londonSpinCoreForm μ hDim b y f f).re ∧
      (londonSpinCoreForm μ hDim b y f f=0→f=0):=by
  let M:=londonSpinfulMass μ f.val
  let K:=∑σ:S→Fin 2,londonGlobalCoreKinetic μ b (fun q=>f.val q σ)
  have hM:0≤M:=Finset.sum_nonneg (fun σ _=>londonGlobalCoreMass_nonneg μ (fun q=>f.val q σ))
  have hK:0≤K:=Finset.sum_nonneg (fun σ _=>londonGlobalCoreKinetic_nonneg μ b (fun q=>f.val q σ))
  have H:= (londonSpinCoreForm_bounds μ hDim b y f).1
  change (1/4:ℝ)*K+M≤(londonSpinCoreForm μ hDim b y f f).re at H
  refine ⟨by linarith only [H,hM,hK],?_⟩
  intro hF
  rw [hF,Complex.zero_re] at H
  have hM0:M=0:=by linarith only [H,hM,hK]
  have hEach(σ:S→Fin 2):londonGlobalCoreMass μ (fun q=>f.val q σ)=0:=by
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun t (_:t∈(Finset.univ:Finset (S→Fin 2)))=>londonGlobalCoreMass_nonneg μ (fun q=>f.val q t))).mp hM0 σ (Finset.mem_univ _)
  apply Subtype.ext
  funext q σ
  change f.val q σ=0
  have hAE:∀ᵐq:S→LondonSpace ∂londonManyMeasure μ S,f.val q σ=0:=by
    have hI:Integrable (fun q=>‖f.val q σ‖^2) (londonManyMeasure μ S):=
      ((londonCompactSpinCore_smooth f σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact f σ) : MemLp _ 2 (londonManyMeasure μ S)).norm.integrable_sq
    have H:=(integral_eq_zero_iff_of_nonneg (fun q=>sq_nonneg ‖f.val q σ‖) hI).1 (hEach σ)
    filter_upwards [H] with p hp
    exact norm_eq_zero.mp (pow_eq_zero hp)
  by_contra hn
  let U:={p:S→LondonSpace|f.val p σ≠0}
  have hO:IsOpen U:=(isOpen_ne : IsOpen {z:ℂ|z≠0}).preimage (londonCompactSpinCore_smooth f σ).continuous
  have hP:0<(londonManyMeasure μ S) U:=hO.measure_pos _ ⟨q,hn⟩
  have hZ:(londonManyMeasure μ S) U=0:=ae_iff.mp hAE
  rw [hZ] at hP;exact (lt_irrefl _) hP

structure LondonSpinEnergyCarrier (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
    (hDim:finrank ℝ LondonSpace=3)(b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(y:S→LondonSpace)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ) where
  core:LondonCompactSpinCore A c

def londonSpinCarrierEquiv:LondonSpinEnergyCarrier μ hDim b y A c≃LondonCompactSpinCore A c where
  toFun:=LondonSpinEnergyCarrier.core
  invFun:=LondonSpinEnergyCarrier.mk
  left_inv:=fun f=>by cases f;rfl
  right_inv:=fun _=>rfl
instance londonSpinCarrierAddGroup:AddCommGroup (LondonSpinEnergyCarrier μ hDim b y A c):=londonSpinCarrierEquiv.addCommGroup
instance londonSpinCarrierModule:Module ℂ (LondonSpinEnergyCarrier μ hDim b y A c):=londonSpinCarrierEquiv.module ℂ

instance londonSpinEnergyInnerCore:InnerProductSpace.Core ℂ (LondonSpinEnergyCarrier μ hDim b y A c) where
  inner:=fun f g=>londonSpinCoreForm μ hDim b y f.core g.core
  conj_inner_symm:=fun f g=>by simpa only [Complex.star_def] using londonSpinCoreForm_conj μ hDim b y f.core g.core
  re_inner_nonneg:=fun f=>(londonSpinCoreForm_definite (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) f.core).1
  add_left:=fun f g h=>londonSpinCoreForm_add μ hDim b y f.core g.core h.core
  smul_left:=fun f g a=>by simpa only [Complex.star_def] using londonSpinCoreForm_smul μ hDim b y a f.core g.core
  definite:=fun f h=>londonSpinCarrierEquiv.injective ((londonSpinCoreForm_definite (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) f.core).2 h)

instance londonSpinEnergyNormedAddGroup:NormedAddCommGroup (LondonSpinEnergyCarrier μ hDim b y A c):=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
instance londonSpinEnergyNormedSpace:NormedSpace ℂ (LondonSpinEnergyCarrier μ hDim b y A c):=
  InnerProductSpace.Core.toNormedSpace
instance londonSpinEnergyInnerProduct:InnerProductSpace ℂ (LondonSpinEnergyCarrier μ hDim b y A c):=
  InnerProductSpace.ofCore londonSpinEnergyInnerCore

theorem londonSpinEnergyCarrier_norm (f:LondonSpinEnergyCarrier μ hDim b y A c):
    ‖f‖^2=(londonSpinCoreForm μ hDim b y f.core f.core).re:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

abbrev LondonSpinEnergyHilbert (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
    (hDim:finrank ℝ LondonSpace=3)(b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(y:S→LondonSpace)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):=
  Completion (LondonSpinEnergyCarrier μ hDim b y A c)

#print axioms londonSpinCoreForm_definite
#print axioms londonSpinEnergyInnerCore
#print axioms londonSpinEnergyCarrier_norm
end
end LondonLower
