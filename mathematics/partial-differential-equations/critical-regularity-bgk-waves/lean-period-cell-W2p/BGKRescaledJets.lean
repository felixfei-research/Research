import BGKJetPointwise

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology SchwartzMap

def spatialD (F : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ := deriv (fun t => F t v) x
def velocityD (F : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ := deriv (F x) v

def classicalJets (F : ℝ → ℝ → ℝ) (x v : ℝ) : Fin 6 → ℝ :=
  ![F x v, spatialD F x v, velocityD F x v,
    spatialD (spatialD F) x v, velocityD (spatialD F) x v, velocityD (velocityD F) x v]

def modelJets (g : ℝ → ℝ) (y b α β v : ℝ) : Fin 6 → ℝ :=
  let s₀ := signedBranch g y (b*v)
  let s₁ := signedBranchD g y (b*v)
  let s₂ := signedBranchDD g y (b*v)
  ![b*s₀, -b^2*s₁*α, b^2*s₁*(b*v),
    b^3*(s₂*α^2-s₁*β), -b^3*s₂*(b*v)*α, b^3*(s₂*(b*v)^2+s₁)]

theorem actual_rescaled_jets (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) {φ D A : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (D x) x) (hD : ∀ x, HasDerivAt D (A x) x)
    (hb : ∀ x, |φ x|<q^2/4) (b x v : ℝ) :
    classicalJets (fun x v => b*signedBranch g (φ (b*x)) (b*v)) x v =
      modelJets g (φ (b*x)) b (D (b*x)) (A (b*x)) v := by
  let F := fun x v => b*signedBranch g (φ (b*x)) (b*v)
  let B := fun x v => signedBranch g (φ x) v
  have X (x v) : spatialD B x v = -signedBranchD g (φ x) v*D x :=
    ((signed_y_deriv hq hf g.differentiable _ v).comp x (hφ x)).deriv
  have V (x v) : velocityD B x v = signedBranchD g (φ x) v*v :=
    (signed_velocity_deriv hq hf g.differentiable _ v (hb x)).deriv
  have compX (x v) : spatialD F x v=b^2*spatialD B (b*x) (b*v) := by
    have h := (((signed_y_deriv hq hf g.differentiable (φ (b*x)) (b*v)).comp (b*x) (hφ (b*x))).comp x
      ((hasDerivAt_id x).const_mul b)).const_mul b
    rw [X,spatialD]
    convert h.deriv using 1 <;> simp [F,Function.comp_def,id] <;> ring
  have compV (x v) : velocityD F x v=b^2*velocityD B (b*x) (b*v) := by
    have h := (((signed_velocity_deriv hq hf g.differentiable _ (b*v) (hb (b*x))).comp v
      ((hasDerivAt_id v).const_mul b))).const_mul b
    rw [V,velocityD]
    convert h.deriv using 1 <;> simp [F,Function.comp_def,id] <;> ring
  have compXX : spatialD (spatialD F) x v=b^3*(signedBranchDD g (φ (b*x)) (b*v)*D (b*x)^2-
      signedBranchD g (φ (b*x)) (b*v)*A (b*x)) := by
    have h := ((xx_jet g hq hf hφ (b*x) (b*v) _ (hD (b*x))).comp x
      ((hasDerivAt_id x).const_mul b)).const_mul (b^2)
    change deriv (fun t => spatialD F t v) x = _
    simp_rw [compX]
    convert h.deriv using 1 <;> simp [spatialD,B,Function.comp_def,id] <;> ring
  have compXV : velocityD (spatialD F) x v =
      -b^3*signedBranchDD g (φ (b*x)) (b*v)*(b*v)*D (b*x) := by
    have h := ((xv_jet g hq hf hφ (b*x) (b*v) (hb (b*x))).comp v
      ((hasDerivAt_id v).const_mul b)).const_mul (b^2)
    change deriv (spatialD F x) v = _
    have HH : spatialD F x = fun z => b^2*spatialD B (b*x) (b*z) := funext (compX x)
    rw [HH]
    convert h.deriv using 1 <;> simp [spatialD,B,Function.comp_def,id] <;> ring
  have compVV : velocityD (velocityD F) x v =
      b^3*(signedBranchDD g (φ (b*x)) (b*v)*(b*v)^2+signedBranchD g (φ (b*x)) (b*v)) := by
    have h := ((vv_jet g hq hf (φ (b*x)) (b*v) (hb (b*x))).comp v
      ((hasDerivAt_id v).const_mul b)).const_mul (b^2)
    change deriv (velocityD F x) v = _
    have HH : velocityD F x = fun z => b^2*velocityD B (b*x) (b*z) := funext (compV x)
    rw [HH]
    convert h.deriv using 1 <;> simp [velocityD,B,Function.comp_def,id] <;> ring
  change classicalJets F x v = _
  unfold classicalJets modelJets
  rw [compX,compV,X,V,compXX,compXV,compVV]
  funext i
  fin_cases i <;> simp [F] <;> ring

theorem homogeneous_jets (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (x v : ℝ) :
    classicalJets (fun _ : ℝ => (g : ℝ → ℝ)) x v = modelJets g 0 1 0 0 v := by
  have T := actual_rescaled_jets g hq hf (φ:=fun _=>0) (D:=fun _=>0)
    (A:=fun _=>0) (fun t=>hasDerivAt_const t _) (fun t=>hasDerivAt_const t _)
    (by intro t; simp; positivity) 1 x v
  have H : (fun x v : ℝ => (1:ℝ)*signedBranch g ((fun _ : ℝ => (0:ℝ)) (1*x)) (1*v)) =
      fun _ : ℝ => (g : ℝ → ℝ) := by
    funext x v
    simpa only [one_mul,signedBranch,sub_zero] using signed_profile_recovery g v
  rwa [H] at T
end BGKEnergyOrbit
