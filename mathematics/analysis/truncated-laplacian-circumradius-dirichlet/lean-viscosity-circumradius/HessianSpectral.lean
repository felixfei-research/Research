import Circumradius
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Rayleigh
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem second_deriv_line_eq_hessian {G : V → ℝ} {x : V}
    (hG : ContDiffAt ℝ 2 G x) (e : V) (t : ℝ) :
    deriv (deriv (fun s : ℝ => G (x+(s-t) • e))) t =
      fderiv ℝ (fderiv ℝ G) x e e := by
  let L := fun s : ℝ => x+(s-t) • e
  have hL (s) : HasDerivAt L e s := by
    convert (((hasDerivAt_id s).sub_const t).smul_const e).const_add x using 1
    simp
  have hLt : L t = x := by simp [L]
  have hT : Tendsto L (𝓝 t) (𝓝 x) := by
    have h : Tendsto L (𝓝 t) (𝓝 (L t)) := (hL t).continuousAt
    simpa only [hLt] using h
  have hEv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 G z := hG.eventually (by norm_num)
  have hFirst : deriv (G ∘ L) =ᶠ[𝓝 t] fun s => fderiv ℝ G (L s) e := by
    filter_upwards [hT.eventually hEv] with s hs
    exact (((hs.differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt s (hL s)).deriv
  have hD := ((hG.fderiv_right (m:=1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt
  rw [← hLt] at hD
  have hd := hD.comp_hasDerivAt t (hL t)
  have hdd := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt t hd)
  change deriv (deriv (G ∘ L)) t = _
  have H := (hdd.congr_of_eventuallyEq hFirst).deriv
  rw [hLt] at H
  exact H

def hessianOperator (G : V → ℝ) (x : V) : V →L[ℝ] V :=
  ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (fderiv ℝ (fderiv ℝ G) x)

theorem hessianOperator_inner (G : V → ℝ) (x v w : V) :
    @inner ℝ V _ (hessianOperator G x v) w = fderiv ℝ (fderiv ℝ G) x v w :=
  InnerProductSpace.toDual_symm_apply

def largestHessian (G : V → ℝ) (x : V) : ℝ :=
  sSup ((fun e : V => @inner ℝ V _ (hessianOperator G x e) e) '' Metric.sphere 0 1)

theorem largestHessian_spec (G : V → ℝ) (x : V) :
    ∃ e : V, ‖e‖ = 1 ∧
      largestHessian G x = @inner ℝ V _ (hessianOperator G x e) e ∧
      ∀ v : V, ‖v‖ = 1 → @inner ℝ V _ (hessianOperator G x v) v ≤ largestHessian G x := by
  let f := fun e : V => @inner ℝ V _ (hessianOperator G x e) e
  have hf : Continuous f := (hessianOperator G x).continuous.inner continuous_id
  obtain ⟨e,he,hmax⟩ := (isCompact_sphere (0:V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  have H : IsGreatest (f '' Metric.sphere 0 1) (f e) := by
    refine ⟨mem_image_of_mem _ he,?_⟩
    rintro q ⟨v,hv,rfl⟩
    exact hmax hv
  have hh : largestHessian G x = f e := H.csSup_eq
  refine ⟨e,by simpa [Metric.mem_sphere,dist_zero_right] using he,hh,?_⟩
  intro v hv
  rw [hh]
  exact hmax (by simpa [Metric.mem_sphere,dist_zero_right] using hv)

theorem largestHessian_eigenpair {G : V → ℝ} {x : V} (hG : ContDiffAt ℝ 2 G x) :
    ∃ e : V, ‖e‖ = 1 ∧ hessianOperator G x e = largestHessian G x • e := by
  let T := hessianOperator G x
  have hs := hG.isSymmSndFDerivAt (by simp)
  have hSym : T.IsSymmetric := by
    intro v w
    change @inner ℝ V _ (T v) w = @inner ℝ V _ v (T w)
    rw [real_inner_comm (T w) v]
    exact (hessianOperator_inner G x v w).trans ((hs v w).trans (hessianOperator_inner G x w v).symm)
  have hSA : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hSym
  obtain ⟨e,he,heq,hall⟩ := largestHessian_spec G x
  have hLoc : IsMaxOn T.reApplyInnerSelf (Metric.sphere (0:V) ‖e‖) e := by
    intro v hv
    have hv' : ‖v‖=1 := by simpa [Metric.mem_sphere,dist_zero_right,he] using hv
    change @inner ℝ V _ (T v) v ≤ @inner ℝ V _ (T e) e
    exact (hall v hv').trans heq.le
  have hEig := hSA.eq_smul_self_of_isLocalExtrOn (Or.inr hLoc.localize)
  have hRay : T.rayleighQuotient e = largestHessian G x := by
    simpa [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf,T,he] using heq.symm
  refine ⟨e,he,?_⟩
  simpa [hRay,T] using hEig

theorem eigenvalue_le_largestHessian {G : V → ℝ} {x v : V} {ell : ℝ} (hv : v ≠ 0)
    (hE : hessianOperator G x v = ell • v) : ell ≤ largestHessian G x := by
  let e := ‖v‖⁻¹ • v
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : ‖e‖ = 1 := by simp [e,norm_smul,inv_mul_cancel₀ hnv.ne']
  have hE' : hessianOperator G x e = ell • e := by
    change hessianOperator G x (‖v‖⁻¹ • v) = ell • (‖v‖⁻¹ • v)
    rw [map_smul,hE,smul_comm]
  obtain ⟨_,_,_,hm⟩ := largestHessian_spec G x
  have H := hm e he
  rwa [hE',real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one] at H

def SpectralSupersolution (Ω : Set V) (μ : ℝ) (u : V → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ G : V → ℝ, G x = u x →
    (∀ᶠ y in 𝓝 x, G y ≤ u y) → ContDiffAt ℝ 2 G x →
    largestHessian G x + μ*u x ≤ 0

theorem spectral_supersolution_iff {Ω : Set V} {μ : ℝ} {u : V → ℝ} :
    SpectralSupersolution Ω μ u ↔ LargestHessianSupersolution Ω μ u := by
  constructor
  · intro hin x hx G hG hle hc e he t
    obtain ⟨v,hv,hz,hm⟩ := largestHessian_spec G x
    rw [second_deriv_line_eq_hessian hc, ← hessianOperator_inner]
    linarith [hin x hx G hG hle hc,hm e he]
  · intro hin x hx G hG hle hc
    obtain ⟨v,hv,hz,_⟩ := largestHessian_spec G x
    have H := hin x hx G hG hle hc v hv 0
    rwa [second_deriv_line_eq_hessian hc,← hessianOperator_inner,← hz] at H

def spectralPrincipal (Ω : Set V) : ℝ :=
  sSup {μ | ∃ u : V → ℝ, LowerSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, 0 < u x) ∧
    SpectralSupersolution Ω μ u}

theorem spectral_principal_equals_circumradius {Ω : Set V} (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) :
    spectralPrincipal Ω = Real.pi^2/(4*circumradius (closure Ω)^2) := by
  simpa only [spectralPrincipal,spectral_supersolution_iff,admissible,principal]
    using viscosity_principal_equals_circumradius ho hc hne hb
end
end TruncatedCircumradius
