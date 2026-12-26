import LondonActualDirectionalChargePotential
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_newton_gradient_directional (x y p:E)(h:x≠y):
    inner ℝ p (londonNewtonGradient x y)=londonCoulombDirectional1 p (x-y):=by
  have hq:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have h3:(‖x-y‖^2:ℝ)^(-3/2:ℝ)=(‖x-y‖^3)⁻¹:=by
    rw [actual_london_normsq_rpow];change ‖x-y‖^(2*(-3/2:ℝ))=_;norm_num [Real.rpow_neg hq.le]
  unfold londonNewtonGradient londonCoulombDirectional1 londonCoulombKernel
  rw [h3,real_inner_smul_right,show y-x= -(x-y) by abel,inner_neg_right,real_inner_comm p (x-y),inv_pow]
  ring

lemma london_newton_gradient_antisymm (x y:E):londonNewtonGradient x y= -londonNewtonGradient y x:=by
  unfold londonNewtonGradient londonCoulombKernel
  rw [norm_sub_rev x y,show y-x= -(x-y) by abel,smul_neg]

lemma london_centered_support_global (f:E→ℝ)(y:E){r:ℝ}(hs:∀x,r≤dist x y→f x=0):
    ∀x,‖y‖+r≤‖x‖→f x=0:=by
  intro x hx;apply hs;rw [dist_eq_norm]
  have H:=norm_add_le (x-y) y
  rw [sub_add_cancel] at H
  linarith

lemma london_centered_support_grad (f:E→ℝ)(hf:ContDiff ℝ 1 f)(y:E){r:ℝ}
    (hs:∀x,r≤dist x y→f x=0)(x:E)(hx:r<dist x y):londonAtomicGradient f x=0:=by
  apply london_atomic_gradient_zero_near f hf x 0
  have H:{z:E|r<dist z y}∈𝓝 x:=(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx
  filter_upwards [H] with z hz
  exact hs z hz.le

/-- Exact exterior interaction of separated derivative charges. Twice
using the genuine exterior Newton relation and the true gradient of the
physical potential evaluates the off-site Coulomb double pairing at the
negative point Hessian; no harmonic averaging/IBP identity is assumed. -/
theorem actual_london_separated_directional_charge_pair
    (hDim:Module.finrank ℝ E=3)(f g:E→ℝ)(hf:ContDiff ℝ 2 f)(hg:ContDiff ℝ 2 g)
    (p q y z:E){r s:ℝ}(hr:0<r)(hs:0<s)(hSep:r+s<dist y z)
    (hfS:∀x,r≤dist x y→f x=0)(hgS:∀x,s≤dist x z→g x=0)
    (hFext:∀x,r<dist x y→londonChargePotential μ f x=londonCoulombKernel x y)
    (hGext:∀x,s<dist x z→londonChargePotential μ g x=londonCoulombKernel x z):
    let ρ:=fun x=>inner ℝ p (londonAtomicGradient f x)
    let σ:=fun x=>inner ℝ q (londonAtomicGradient g x)
    (∫x,ρ x*londonChargePotential μ σ x ∂μ)= -londonCoulombMixed2 p q (z-y):=by
  let ρ:=fun x=>inner ℝ p (londonAtomicGradient f x)
  let σ:=fun x=>inner ℝ q (londonAtomicGradient g x)
  let D:=londonAtomicGradient ρ
  let R:=‖y‖+r+1
  let S:=‖z‖+s+1
  have hR:0<R:=by unfold R;positivity
  have hS:0<S:=by unfold S;positivity
  have hf1:ContDiff ℝ 1 f:=hf.of_le (by norm_num)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have hfs:∀x,R≤‖x‖→f x=0:=fun x hx=>london_centered_support_global f y hfS x (by unfold R at hx;linarith)
  have hgs:∀x,S≤‖x‖→g x=0:=fun x hx=>london_centered_support_global g z hgS x (by unfold S at hx;linarith)
  have hρ:ContDiff ℝ 1 ρ:=london_directional_charge_regular f hf p
  have hρS(x:E)(hx:r<dist x y):ρ x=0:=by unfold ρ;rw [london_centered_support_grad f hf1 y hfS x hx,inner_zero_right]
  have hρs(x:E)(hx:R≤‖x‖):ρ x=0:=by
    apply hρS;rw [dist_eq_norm];have H:=norm_add_le (x-y) y;rw [sub_add_cancel] at H;unfold R at hx;linarith
  obtain ⟨hD,hρD⟩:=london_atomic_gradient_actual ρ hρ
  obtain ⟨hDS,hDI,C,hC,hDB⟩:=actual_london_compact_test_gradient μ ρ D hD hρD hR hρs
  have hρi:=actual_london_compact_scalar_integrable μ ρ hρ.continuous hρs
  obtain ⟨B,hB,hρB⟩:=london_cont_compact_bound ρ hρ.continuous hρs
  have hρs':∀x,R+1≤‖x‖→ρ x=0:=fun x hx=>hρs x (by linarith)
  have hFirst:=actual_london_point_kernel_first_weak μ hDim ρ D hρ.continuous hD hρD hρi hDI hB hC hρB hDB hρs' hDS
  have hIntegrable:=actual_london_newton_gradient_source_integrable μ hDim ρ hρ.continuous hρi hB hρB z
  have hField:=actual_london_direct_charge_field μ ρ D hFirst z
  have hΦ:=actual_london_charge_potential_derivative μ hDim ρ D hρ.continuous hD hρD hC hρB hDB hρs' hDS z
  have hGext'(x:E)(hx:s<dist x z):londonChargePotential μ σ x=londonCoulombDirectional1 q (x-z):=
    actual_london_directional_charge_exterior μ hDim g hg1 q z hS hgs hs hGext x hx
  have hFext'(x:E)(hx:r<dist x y):londonChargePotential μ ρ x=londonCoulombDirectional1 p (x-y):=
    actual_london_directional_charge_exterior μ hDim f hf1 p y hR hfs hr hFext x hx
  have hPair:(∫x,ρ x*londonChargePotential μ σ x ∂μ)= -inner ℝ q (londonShiftedCoulomb μ D z):=by
    rw [hField,show inner ℝ q (∫x,ρ x • londonNewtonGradient z x ∂μ)=(innerSL ℝ q) (∫x,ρ x • londonNewtonGradient z x ∂μ) from rfl,←ContinuousLinearMap.integral_comp_comm _ hIntegrable,←integral_neg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change ρ x*londonChargePotential μ σ x= -inner ℝ q (ρ x • londonNewtonGradient z x)
    by_cases hx:r<dist x y
    · simp [hρS x hx]
    · have hx':dist x y≤r:=le_of_not_gt hx
      have hdist:s<dist x z:=by
        have H:=dist_triangle y x z
        rw [dist_comm y x] at H
        linarith
      have hne:x≠z:=by intro H;subst x;simpa using hs.trans hdist
      rw [hGext' x hdist,←london_newton_gradient_directional x z q hne,london_newton_gradient_antisymm x z]
      simp [real_inner_smul_right]
  have hLine:=actual_london_affine_deriv z q 0
  have hΦ':HasFDerivAt (londonChargePotential μ ρ) (innerSL ℝ (londonShiftedCoulomb μ D z)) (z+(0:ℝ)•q):=by simpa using hΦ
  have hD1:HasDerivAt (fun t:ℝ=>londonChargePotential μ ρ (z+t•q)) (inner ℝ q (londonShiftedCoulomb μ D z)) 0:=by
    rw [real_inner_comm]
    exact hΦ'.comp_hasDerivAt 0 hLine
  have hzy:r<dist z y:=by rw [dist_comm];linarith
  have hn:z-y≠0:=by apply sub_ne_zero.mpr;intro H;subst z;simpa using hr.trans hzy
  have hD2:=actual_london_coulomb_mixed2_deriv (z-y) p q 0 (by simpa using hn)
  have hEq:(fun t:ℝ=>londonChargePotential μ ρ (z+t•q))=ᶠ[𝓝 0] (fun t:ℝ=>londonCoulombDirectional1 p (z-y+t•q)):=by
    have hDistCont:Continuous (fun t:ℝ=>dist (z+t•q) y):=by fun_prop
    have H:{t:ℝ|r<dist (z+t•q) y}∈𝓝 (0:ℝ):=(isOpen_lt continuous_const hDistCont).mem_nhds (by simpa using hzy)
    filter_upwards [H] with t ht
    rw [hFext' _ ht,show z+t•q-y=z-y+t•q by abel]
  have hE:=hD1.unique (hD2.congr_of_eventuallyEq hEq)
  change (∫x,ρ x*londonChargePotential μ σ x ∂μ)= -londonCoulombMixed2 p q (z-y)
  rw [hPair]
  congr 1
  simpa using hE
#print axioms actual_london_separated_directional_charge_pair
end
end LondonLower
