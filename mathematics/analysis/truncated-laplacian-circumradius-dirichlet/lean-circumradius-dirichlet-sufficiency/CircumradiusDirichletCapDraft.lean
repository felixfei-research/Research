import CircumradiusActualViscosityEigenvalue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def LargestHessianViscositySub (Ω : Set E) (μ : ℝ) (u : E→ℝ) : Prop :=
  ∀ x∈Ω,∀ φ : E→ℝ, ContDiffAt ℝ 2 φ x → LowerTestAtH φ u x →
    ∃ e : E, ‖e‖=1 ∧ 0≤deriv (deriv (fun t : ℝ=>φ (x+t • e))) 0+μ*u x

def LargestHessianViscositySolution (Ω : Set E) (μ : ℝ) (u : E→ℝ) : Prop :=
  LargestHessianViscositySuper Ω μ u ∧ LargestHessianViscositySub Ω μ u

set_option maxHeartbeats 1000000 in
theorem subsolution_cap_barrier_comparison {Ω K : Set E} {μ C : ℝ} {u b : E→ℝ}
    (hK : IsCompact K) (hN : K.Nonempty) (hO : IsOpen Ω)
    (hu : ContinuousOn u K) (hb : ContinuousOn b K) (hpos : ∀ x∈K, 0<b x) (hC : 0≤C)
    (hS : LargestHessianViscositySub Ω μ u)
    (hBoundary : ∀ x∈K, x∉interior K ∨ x∉Ω → u x≤C*b x)
    (hSmooth : ∀ x∈interior K, x∈Ω → ContDiffAt ℝ 2 b x)
    (hStrict : ∀ x∈interior K, x∈Ω → ∀ e : E, ‖e‖=1 →
      deriv (deriv (fun t : ℝ=>b (x+t • e))) 0+μ*b x<0) :
    ∀ x∈K, u x≤C*b x := by
  let r := fun x=>u x/b x
  have hr := hu.div hb (fun x hx=>(hpos x hx).ne')
  obtain ⟨x,hx,hMax⟩ := hK.exists_isMaxOn hN hr
  have hMax' (y : E) (hy : y∈K) : r y≤r x := hMax hy
  have hy (y : E) (hy : y∈K) : u y≤r x*b y := (div_le_iff₀ (hpos y hy)).mp (hMax' y hy)
  suffices h : r x≤C from fun y hyK => (hy y hyK).trans
     (mul_le_mul_of_nonneg_right h (hpos y hyK).le)
  by_contra! h
  have hrx : 0<r x := hC.trans_lt h
  have hxi : x∈interior K := by
    by_contra! hh
    exact (not_le_of_gt h) ((div_le_iff₀ (hpos x hx)).mpr (hBoundary x hx (Or.inl hh)))
  have hxO : x∈Ω := by
    by_contra! hh
    exact (not_le_of_gt h) ((div_le_iff₀ (hpos x hx)).mpr (hBoundary x hx (Or.inr hh)))
  have heq : r x*b x=u x := div_mul_cancel₀ _ (hpos x hx).ne'
  have hC2 : ContDiffAt ℝ 2 (fun y=>r x*b y) x := (hSmooth x hxi hxO).const_smul (r x)
  have hTest : LowerTestAtH (fun y=>r x*b y) u x := by
    refine ⟨heq.symm,?_⟩
    exact (show ∀ᶠ y in 𝓝 x, y∈K from mem_interior_iff_mem_nhds.mp hxi).mono fun y hyK=>hy y hyK
  obtain ⟨e,he,hbad⟩ := hS x hxO _ hC2 hTest
  let g := fun t : ℝ=>b (x+t • e)
  have hcd : ContDiffAt ℝ 2 g 0 := by
    let ℓ := fun t : ℝ => x+t • e
    have hℓ0 : ℓ 0=x := by simp [ℓ]
    have h1 : ContDiffAt ℝ 2 ℓ 0 := by dsimp [ℓ]; fun_prop
    have h2 : ContDiffAt ℝ 2 b (ℓ 0) := by rw [hℓ0]; exact hSmooth x hxi hxO
    exact h2.comp 0 h1
  obtain ⟨U,hU,hcdU⟩ := hcd.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨r0,hr0,hSub⟩ := Metric.mem_nhds_iff.mp hU
  have hnear : ∀ᶠ y in 𝓝 (0:ℝ), DifferentiableAt ℝ g y :=
    (show ∀ᶠ y in 𝓝 (0:ℝ), y∈ball 0 r0 from ball_mem_nhds 0 hr0).mono fun _ hy =>
      ((hcdU.mono hSub).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
  have hrd : deriv (fun t=>r x*g t) =ᶠ[𝓝 0] (fun t=>r x*deriv g t) :=
    hnear.mono fun y hyy => (hyy.hasDerivAt.const_mul (r x)).deriv
  change 0≤deriv (deriv (fun t=>r x*g t)) 0+μ*u x at hbad
  rw [hrd.deriv_eq] at hbad
  have hdd : DifferentiableAt ℝ (deriv g) 0 := by
    have hD := (hcd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).differentiableAt.comp 0 hD
  rw [(hdd.hasDerivAt.const_mul (r x)).deriv,←heq] at hbad
  have hlt := mul_neg_of_pos_of_neg hrx (hStrict x hxi hxO e he)
  change r x*(deriv (deriv g) 0+μ*b x)<0 at hlt
  nlinarith only [hbad,hlt]

#print axioms subsolution_cap_barrier_comparison
end
end Circumradius
