import OseenActualCartesianField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
open Real Set Filter
noncomputable section
namespace OseenRecovery

def regularChart (T γ l0 l r r0:ℝ) : Set Vec3 :=
  {x | x∈chartDomain ∧ x 0≠32 ∧ x 0≠T ∧ x 0≠T+γ ∧ x 1≠l0 ∧ x 1≠l ∧ x 1≠r ∧ x 1≠r0}

def coordinateField (T γ l0 l r r0 N:ℝ) (x:Vec3) : Vec3 :=
  physicalField T γ l0 l r r0 N (x 0) (x 1) (x 2)

theorem chartDomain_open : IsOpen chartDomain := by
  unfold chartDomain
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 1) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt (continuous_apply 2) continuous_const))))

theorem chart_contDiff : ContDiff ℝ 1 chartMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [chartMap,chart,eR] <;> fun_prop

theorem chartDerivative_ker (x:Vec3) (hx:x∈chartDomain) :
    LinearMap.ker (chartDerivative x).toLinearMap=⊥ := by
  by_contra h
  have hz := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
  change (chartDerivative x).det=0 at hz
  rw [chartDerivativeDet] at hz
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2.1
  exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (Real.exp_pos _).ne')) hsin.ne') hz

def chartEquiv (x:Vec3) (hx:x∈chartDomain) : Vec3≃L[ℝ]Vec3 :=
  ContinuousLinearEquiv.ofBijective (chartDerivative x) (chartDerivative_ker x hx)
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp (chartDerivative_ker x hx))

theorem chartEquiv_coe (x:Vec3) (hx:x∈chartDomain) : (chartEquiv x hx : Vec3→L[ℝ]Vec3)=chartDerivative x := rfl

theorem coordinateField_differentiable (T γ l0 l r r0 N:ℝ) (x:Vec3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (hx:x∈regularChart T γ l0 l r r0) :
    DifferentiableAt ℝ (coordinateField T γ l0 l r r0 N) x := by
  obtain ⟨hxd,h32,hxt,hxγ,hx0,hxl,hxr,hxr0⟩ := hx
  let p := fun z:Vec3=>physicalParams T γ l0 l r r0 N (z 0) (z 1)
  obtain ⟨ha,hb⟩ := scheduleDerivatives T γ (x 0) hT hγ hxd.1 h32 hxt hxγ
  have ht := taper_derivative l0 l r r0 (x 1) h1 h2 h3 hx0 hxl hxr hxr0
  have hsa : DifferentiableAt ℝ (fun z:Vec3=>scheduleA T (z 0)) x := by
    exact ha.differentiableAt.comp x (by fun_prop : DifferentiableAt ℝ (fun z:Vec3=>z 0) x)
  have hsb : DifferentiableAt ℝ (fun z:Vec3=>scheduleB T γ (z 0)) x := by
    exact hb.differentiableAt.comp x (by fun_prop : DifferentiableAt ℝ (fun z:Vec3=>z 0) x)
  have hht : DifferentiableAt ℝ (fun z:Vec3=>taper l0 l r r0 (z 1)) x := by
    exact ht.differentiableAt.comp x (by fun_prop : DifferentiableAt ℝ (fun z:Vec3=>z 1) x)
  have hξ : DifferentiableAt ℝ (fun z:Vec3=>N*(z 1-Real.pi/2)) x := by fun_prop
  have hα : DifferentiableAt ℝ (fun z=>α (p z)) x := (hht.mul hsa).mul hξ.cos
  have hB : DifferentiableAt ℝ (fun z=>B (p z) N⁻¹) x :=
    (by fun_prop : DifferentiableAt ℝ (fun _ : Vec3=>N⁻¹) x).mul (((hht.pow 2).mul hsb).mul ((by fun_prop : DifferentiableAt ℝ (fun _ : Vec3=>(2:ℝ)) x).mul hξ).sin)
  have hBsmall := B_lt_one_physical T γ l0 l r r0 N (x 0) (x 1) hT hγ h1 h2 h3 hN hxd.1
  have hR0 : 0<1-(B (p x) N⁻¹)^2 := by
    have hh : (B (p x) N⁻¹)^2<(1:ℝ)^2 := sq_lt_sq.mpr (by simpa using hBsmall)
    linarith
  have hR : DifferentiableAt ℝ (fun z=>R (p z) N⁻¹) x := ((by fun_prop : DifferentiableAt ℝ (fun _ : Vec3=>(1:ℝ)) x).sub (hB.pow 2)).sqrt hR0.ne'
  have hA : DifferentiableAt ℝ (fun z=>A (p z) N⁻¹) x := hR.mul hα.cos
  have hC : DifferentiableAt ℝ (fun z=>C (p z) N⁻¹) x := hR.mul hα.sin
  have her (i:Fin 3) : DifferentiableAt ℝ (fun z:Vec3=>eR (z 1) (z 2) i) x := by fin_cases i <;> simp [eR] <;> fun_prop
  have het (i:Fin 3) : DifferentiableAt ℝ (fun z:Vec3=>eθ (z 1) (z 2) i) x := by fin_cases i <;> simp [eθ] <;> fun_prop
  have hep (i:Fin 3) : DifferentiableAt ℝ (fun z:Vec3=>eφ (z 2) i) x := by fin_cases i <;> simp [eφ] <;> fun_prop
  apply differentiableAt_pi.mpr
  intro i
  exact ((hA.mul (her i)).add (hB.mul (het i))).add (hC.mul (hep i))

theorem cartField_differentiableAt_chart (T γ l0 l r r0 N:ℝ) (x:Vec3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (hx:x∈regularChart T γ l0 l r r0) :
    DifferentiableAt ℝ (cartField T γ l0 l r r0 N) (chartMap x) := by
  let e:=chartEquiv x hx.1
  have hcd : HasStrictFDerivAt chartMap (e:Vec3→L[ℝ]Vec3) x := (chart_contDiff.contDiffAt).hasStrictFDerivAt' (chart_hasFDerivAt x) le_rfl
  let inv := HasStrictFDerivAt.localInverse chartMap e x hcd
  have hinv : HasFDerivAt inv (e.symm:Vec3→L[ℝ]Vec3) (chartMap x) := hcd.to_localInverse.hasFDerivAt
  have hi : inv (chartMap x)=x := hcd.localInverse_apply_image
  have hf := (coordinateField_differentiable T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx).hasFDerivAt
  have hf' : HasFDerivAt (coordinateField T γ l0 l r r0 N) (fderiv ℝ (coordinateField T γ l0 l r r0 N) x) (inv (chartMap x)) := by rw [hi]; exact hf
  have hh := hf'.comp (chartMap x) hinv
  have hloc : ∀ᶠ z in nhds (chartMap x),inv z∈chartDomain := by
    apply hinv.continuousAt
    rw [hi]
    exact chartDomain_open.mem_nhds hx.1
  have he : cartField T γ l0 l r r0 N =ᶠ[nhds (chartMap x)] coordinateField T γ l0 l r r0 N ∘ inv := by
    filter_upwards [hloc,hcd.eventually_right_inverse] with y hy hi'
    have h := cartFieldChart T γ l0 l r r0 N (inv y) hy
    change chartMap (inv y)=y at hi'
    rw [hi'] at h
    exact h
  exact (hh.congr_of_eventuallyEq he).differentiableAt

#print axioms chart_contDiff
#print axioms coordinateField_differentiable
#print axioms cartField_differentiableAt_chart
end OseenRecovery
