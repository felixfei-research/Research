import TransportGeometry
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace VirasoroDistance
open Set Function MeasureTheory Filter
open scoped Topology

abbrev turn : ℝ := 2*Real.pi

structure SmoothLift where
  f : ℝ → ℝ
  inv : ℝ → ℝ
  leftInv : LeftInverse inv f
  rightInv : RightInverse inv f
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  smoothInv : ContDiff ℝ (⊤ : ℕ∞) inv
  jacPos : ∀ x, 0 < deriv f x
  equivariant : ∀ x, f (x+turn) = f x+turn

def SmoothLift.ell (g : SmoothLift) (x : ℝ) : ℝ := Real.log (deriv g.f x)

theorem SmoothLift.jac_periodic (g : SmoothLift) : Periodic (deriv g.f) turn := by
  intro x
  have hd (x) := (g.smooth.differentiable (by norm_num) x).hasDerivAt
  have U := (hd (x+turn)).comp x ((hasDerivAt_id x).add_const turn)
  have V := (hd x).add_const turn
  have V' : HasDerivAt (fun u => g.f (u+turn)) (deriv g.f x) x := by
    simp only [g.equivariant]; exact V
  exact (by simpa using U.unique V')

theorem SmoothLift.jac_cont (g : SmoothLift) : Continuous (deriv g.f) :=
  g.smooth.continuous_deriv (by norm_num)

theorem SmoothLift.ell_smooth (g : SmoothLift) : ContDiff ℝ (⊤ : ℕ∞) g.ell := by
  have Dj : ContDiff ℝ (⊤ : ℕ∞) (deriv g.f) :=
    ContDiff.deriv' (by simpa using g.smooth)
  exact Dj.log (fun x => (g.jacPos x).ne')

theorem SmoothLift.ell_periodic (g : SmoothLift) : Periodic g.ell turn := by
  intro x
  unfold SmoothLift.ell
  rw [g.jac_periodic x]

def SmoothLift.rightComp (g ψ : SmoothLift) : SmoothLift where
  f := g.f ∘ ψ.f
  inv := ψ.inv ∘ g.inv
  leftInv x := by rw [Function.comp_apply,Function.comp_apply,g.leftInv,ψ.leftInv]
  rightInv x := by rw [Function.comp_apply,Function.comp_apply,ψ.rightInv,g.rightInv]
  smooth := g.smooth.comp ψ.smooth
  smoothInv := ψ.smoothInv.comp g.smoothInv
  jacPos x := by
    rw [deriv_comp x (g.smooth.differentiable (by norm_num) _) (ψ.smooth.differentiable (by norm_num) _)]
    exact mul_pos (g.jacPos _) (ψ.jacPos _)
  equivariant x := by simp [Function.comp_def,ψ.equivariant,g.equivariant]

theorem SmoothLift.rightComp_ell (g ψ : SmoothLift) (x : ℝ) :
    (g.rightComp ψ).ell x = g.ell (ψ.f x) + ψ.ell x := by
  unfold SmoothLift.ell rightComp
  rw [deriv_comp x (g.smooth.differentiable (by norm_num) _) (ψ.smooth.differentiable (by norm_num) _),
    Real.log_mul (g.jacPos _).ne' (ψ.jacPos _).ne']

def centerDrift (ellT ellX : ℝ → ℝ) : ℝ :=
  (1/2:ℝ)*(∫ x in (0:ℝ)..turn, ellT x*ellX x)

def bottCocycle (g ψ : SmoothLift) : ℝ :=
  (1/2:ℝ)*(∫ x in (0:ℝ)..turn, g.ell (ψ.f x)*deriv ψ.ell x)

theorem rightComp_centerDrift (ψ : SmoothLift)
    (ellT ellX : ℝ → ℝ) (hT : Continuous ellT) (hX : Continuous ellX)
    (hTp : Periodic ellT turn) (hXp : Periodic ellX turn) :
    centerDrift (ellT ∘ ψ.f) (fun x => ellX (ψ.f x)*deriv ψ.f x + deriv ψ.ell x) =
      centerDrift ellT ellX + (1/2:ℝ)*(∫ x in (0:ℝ)..turn, ellT (ψ.f x)*deriv ψ.ell x) := by
  have hψ := ψ.smooth.continuous
  have hP : Continuous (fun x => ellT (ψ.f x)*ellX (ψ.f x)*deriv ψ.f x) :=
    ((hT.comp hψ).mul (hX.comp hψ)).mul ψ.jac_cont
  have hQ : Continuous (fun x => ellT (ψ.f x)*deriv ψ.ell x) :=
    (hT.comp hψ).mul (ψ.ell_smooth.continuous_deriv (by norm_num))
  have H := VirasoroCritical.periodic_lift_change_of_variables ψ.f (deriv ψ.f)
    (fun x => ellT x*ellX x) (fun x => (ψ.smooth.differentiable (by norm_num) x).hasDerivAt)
    ψ.jac_cont ψ.equivariant (hT.mul hX) (hTp.mul hXp)
  unfold centerDrift
  simp only [Function.comp_apply,mul_add,← mul_assoc]
  rw [intervalIntegral.integral_add (hP.intervalIntegrable _ _) (hQ.intervalIntegrable _ _)]
  rw [H]
  ring

#print axioms SmoothLift.rightComp_ell
#print axioms rightComp_centerDrift
end VirasoroDistance
end
