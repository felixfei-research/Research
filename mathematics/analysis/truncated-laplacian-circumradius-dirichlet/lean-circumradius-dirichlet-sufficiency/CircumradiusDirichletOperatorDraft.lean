import CircumradiusDirichletCapDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

def rayleighSup (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ := sSup ((fun e=>B e e) '' sphere (0:E) 1)

theorem rayleighSup_bdd (B : E →L[ℝ] E →L[ℝ] ℝ) :
    BddAbove ((fun e=>B e e) '' sphere (0:E) 1) :=
  ((isCompact_sphere (0:E) 1).image (B.continuous.clm_apply continuous_id)).bddAbove

theorem rayleighSup_le_add (A B : E →L[ℝ] E →L[ℝ] ℝ) : rayleighSup A≤rayleighSup B+‖A-B‖ := by
  unfold rayleighSup
  apply csSup_le ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _)
  rintro _ ⟨e,he,rfl⟩
  have he' : ‖e‖=1 := by simpa [mem_sphere,dist_eq_norm] using he
  have hB := le_csSup (rayleighSup_bdd B) ⟨e,he,rfl⟩
  have hA : A e e-B e e≤‖A-B‖ := by
    have h1 := ((A-B) e).le_opNorm e
    have h2 := (A-B).le_opNorm e
    rw [he',mul_one] at h1 h2
    have h3 := (le_abs_self ((A-B) e e)).trans ((Real.norm_eq_abs _).ge.trans (h1.trans h2))
    simpa only [ContinuousLinearMap.sub_apply] using h3
  linarith

theorem rayleighSup_continuous : Continuous (rayleighSup : (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) := by
  apply (show LipschitzWith 1 (rayleighSup : (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  change |rayleighSup x-rayleighSup y|≤‖x-y‖
  rw [abs_le]
  have hXY := rayleighSup_le_add x y
  have hYX := rayleighSup_le_add y x
  erw [norm_sub_rev y x] at hYX
  constructor <;> linarith

theorem largest_hessian_continuous_at (φ : E→ℝ) (x : E) (hφ : ContDiffAt ℝ 2 φ x) :
    ContinuousAt (largestHessianRayleighValue φ) x := by
  exact rayleighSup_continuous.continuousAt.comp
    (((hφ.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuousAt)

theorem viscositySub_rayleigh_iff (Ω : Set E) (μ : ℝ) (u : E→ℝ) :
    LargestHessianViscositySub Ω μ u ↔
      ∀ x∈Ω,∀ φ : E→ℝ, ContDiffAt ℝ 2 φ x → LowerTestAtH φ u x →
      0≤largestHessianRayleighValue φ x+μ*u x := by
  constructor
  · intro H x hx φ hφ hT
    obtain ⟨e,he,h⟩ := H x hx φ hφ hT
    have hle : actualSecondFrechetRayleigh φ x e≤largestHessianRayleighValue φ x :=
      le_csSup (rayleighSup_bdd _) ⟨e,by simpa [mem_sphere,dist_eq_norm] using he,rfl⟩
    rw [actual_rayleigh_matches_directional_derivative φ x e hφ] at h
    linarith
  · intro H x hx φ hφ hT
    obtain ⟨e,he,hm⟩ := largest_hessian_variational_value_attained φ x
    refine ⟨e,he,?_⟩
    rw [actual_rayleigh_matches_directional_derivative φ x e hφ,←hm]
    exact H x hx φ hφ hT

theorem hessian_const_shift_eq (φ : E→ℝ) (z : E) (a : ℝ) (hφ : ContDiffAt ℝ 2 φ z) :
    largestHessianRayleighValue (fun x=>φ x+a) z=largestHessianRayleighValue φ z := by
  have h := hφ.eventually (by norm_num)
  have he : fderiv ℝ (fun x=>φ x+a) =ᶠ[𝓝 z] fderiv ℝ φ := h.mono (fun y hy =>
    ((hy.differentiableAt (by norm_num)).hasFDerivAt.add_const a).fderiv)
  unfold largestHessianRayleighValue actualSecondFrechetRayleigh
  rw [he.fderiv_eq]

theorem quartic_smooth (x : E) : ContDiff ℝ 2 (fun y : E => ‖y-x‖^4) := by
  have h := (((contDiff_id.sub (contDiff_const (c:=x))).norm_sq (𝕜:=ℝ)).pow 2 :
    ContDiff ℝ 2 (fun y : E => (‖y-x‖^2)^2))
  simpa only [←pow_mul] using h

theorem quartic_axis_second_zero (x e : E) (he : ‖e‖=1) :
    deriv (deriv (fun t : ℝ=> ‖x+t • e-x‖^4)) 0=0 := by
  have h : (fun t : ℝ=> ‖x+t • e-x‖^4)=(fun t : ℝ=>t^4) := by
    funext t
    rw [show x+t • e-x=t • e by abel,norm_smul,he,mul_one,Real.norm_eq_abs]
    exact (Even.pow_abs (show Even (4:ℕ) by decide) t)
  rw [h,show deriv (fun t : ℝ=>t^4)=(fun t=>4*t^3) from funext fun t=>by
    simpa using ((hasDerivAt_id t).pow 4).deriv]
  simpa using (((hasDerivAt_id (0:ℝ)).pow 3).const_mul 4).deriv

#print axioms largest_hessian_continuous_at
#print axioms viscositySub_rayleigh_iff
end
end Circumradius
