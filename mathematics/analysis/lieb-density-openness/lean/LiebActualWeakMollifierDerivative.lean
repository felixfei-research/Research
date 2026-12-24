import LiebActualWeakMollifierStrong

/-! Actual distributional Hilbert Cartesian derivatives, tested
against arbitrary scalar C∞c functions. Translating a normalized
compact bump and using the weak identity proves that its literal
convolution differentiates to convolution of the supplied weak
field; no existing strong approximation or derivative is assumed. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def ActualDistributionalConfigurationPair (v:X→H) (w:I→X→H) : Prop :=
  ∀ (i:I) (φ:ActualScalarSmoothTest X),
    (∫ x,(fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) • v x)+
    (∫ x,φ.value x • w i x)=0

theorem actual_translated_bump_test (r:ℝ) (hr:0<r) (x:X) :
    ∃ φ:ActualScalarSmoothTest X,φ.value=(fun y=>(actualSmoothBump r hr : ContDiffBump (0:X)).normed volume (x-y)) ∧
      ∀ (y:X) (i:I),fderiv ℝ φ.value y (actualParticleCoordinateDirection i.1 i.2)=
        -(fderiv ℝ ((actualSmoothBump r hr : ContDiffBump (0:X)).normed volume) (x-y) (actualParticleCoordinateDirection i.1 i.2)) := by
  let B:ContDiffBump (0:X):=actualSmoothBump r hr
  let k:=B.normed volume
  let f (y:X):=k (x-y)
  have hkS:ContDiff ℝ ∞ k := B.contDiff_normed
  have hkC:HasCompactSupport k := B.hasCompactSupport_normed
  have hS:ContDiff ℝ ∞ f := hkS.comp (contDiff_const.sub contDiff_id)
  have hK:HasCompactSupport f := by
    refine HasCompactSupport.intro (hkC.isCompact.image (show Continuous (fun y:X=>x-y) from continuous_const.sub continuous_id)) ?_
    intro y hy
    by_contra hn
    have hmem:x-y∈tsupport k:=subset_closure hn
    exact hy ⟨x-y,hmem,by simp⟩
  refine ⟨⟨f,hS,hK⟩,rfl,?_⟩
  intro y i
  have hD:=((hkS.differentiable (by simp) (x-y)).hasFDerivAt).comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ f y _=_
  change HasFDerivAt f _ y at hD
  rw [hD.fderiv]
  simp [k,B]

theorem actual_mollify_directional_deriv (v:X→H) (hv:MemLp v 2) (r:ℝ) (hr:0<r) (x e:X) :
    fderiv ℝ (actualMollify r hr v) x e=
    ∫ y,(fderiv ℝ ((actualSmoothBump r hr : ContDiffBump (0:X)).normed volume) (x-y) e) • v y := by
  let B:ContDiffBump (0:X):=actualSmoothBump r hr
  let k:=B.normed volume
  let L : H→L[ℝ] ℝ→L[ℝ] H := (lsmul ℝ ℝ).flip
  have hloc:LocallyIntegrable v volume:=hv.locallyIntegrable (by norm_num)
  have hk:ContDiff ℝ 1 k:=B.contDiff_normed
  have hEq:(v ⋆[L,volume] k)=actualMollify r hr v := convolution_flip _  
  rw [←hEq,(B.hasCompactSupport_normed.hasFDerivAt_convolution_right L hloc hk x).fderiv,
    convolution_precompR_apply L hloc (B.hasCompactSupport_normed.fderiv ℝ)
      (hk.continuous_fderiv le_rfl)]
  rfl

theorem actual_mollify_weak_derivative (v:X→H) (w:I→X→H) (hv:MemLp v 2) (hw:∀ i,MemLp (w i) 2)
    (hWeak:ActualDistributionalConfigurationPair v w) (r:ℝ) (hr:0<r) (x:X) (i:I) :
    fderiv ℝ (actualMollify r hr v) x (actualParticleCoordinateDirection i.1 i.2)=
      actualMollify r hr (w i) x := by
  obtain ⟨φ,hφ,hD⟩:=actual_translated_bump_test (N:=N) (d:=d) r hr x
  let k:=(actualSmoothBump r hr : ContDiffBump (0:X)).normed volume
  let e:=actualParticleCoordinateDirection i.1 i.2
  have h:=hWeak i φ
  simp_rw [hD,hφ,neg_smul,integral_neg] at h
  rw [actual_mollify_directional_deriv v hv r hr x e]
  unfold actualMollify
  rw [convolution_lsmul_swap]
  exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,add_comm] using h)).symm

#print axioms actual_translated_bump_test
#print axioms actual_mollify_directional_deriv
#print axioms actual_mollify_weak_derivative
end LiebFiniteSpinSewing
