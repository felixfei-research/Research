import LondonActualNeutralDipoleRemainder

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Module
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S:Type*} [Fintype S] [DecidableEq S]

/-- True adaptive logarithmic radii give a uniform vanishing coefficient
even if the nearest separation s is arbitrarily large. -/
theorem actual_london_log_dipole_small {A R s:ℝ}(hA:0≤A)(hR:1≤R)(hs:R≤s):
    0≤A*Real.log s ∧ (s^3)⁻¹*(A*Real.log s)^2≤4*A^2/R^2:=by
  have hs0:0<s:=by linarith
  have hR0:0<R:=by linarith
  have hSqrt:0<Real.sqrt s:=Real.sqrt_pos.2 hs0
  have hL:0≤Real.log s:=Real.log_nonneg (hR.trans hs)
  refine ⟨mul_nonneg hA hL,?_⟩
  have H:=Real.log_le_sub_one_of_pos hSqrt
  have Hlog:Real.log s=2*Real.log (Real.sqrt s):=by
    calc
      Real.log s=Real.log ((Real.sqrt s)^2):=by rw [Real.sq_sqrt hs0.le]
      _=2*Real.log (Real.sqrt s):=by rw [Real.log_pow];norm_num
  have hL1:Real.log s≤2*Real.sqrt s:=by linarith only [H,Hlog]
  have hL2:=pow_le_pow_left₀ hL hL1 2
  rw [mul_pow,Real.sq_sqrt hs0.le] at hL2
  have hL3:=mul_le_mul_of_nonneg_left hL2 (sq_nonneg A)
  have h1:(s^3)⁻¹*(A*Real.log s)^2≤4*A^2/s^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hs0)).2
    have E:(s^3)⁻¹*(A*Real.log s)^2*s^2=(A^2*(Real.log s)^2)/s:=by
      field_simp [hs0.ne']
      <;> ring
    rw [E]
    exact (div_le_iff₀ hs0).2 (by nlinarith only [hL3])
  exact h1.trans (div_le_div_of_nonneg_left (by positivity)
    (sq_pos_of_pos hR0) (pow_le_pow_left₀ hR0.le hs 2))

/-- Physical site tensor map hypotheses, with all locality and adjoint
conditions explicit; no desired nonpair estimate is an input. -/
structure LondonNeutralPhysicalBlocks (ell:S→ℝ)(P Q:S→H→ₗ[ℝ]H)
    (X:S×Fin 3→H→ₗ[ℝ]H):Prop where
  Pnorm : ∀i u,‖P i u‖≤‖u‖
  Qnorm : ∀i u,‖Q i u‖≤‖u‖
  Xnorm : ∀i u,‖X i u‖≤ell i.1*‖u‖
  partition : ∀i u,P i u+Q i u=u
  parity : ∀i u,P i.1 (X i (P i.1 u))=0
  adj : ∀i u z,inner ℝ u (londonRaiseBlock (P i.1) (Q i.1) (X i) z)=
      inner ℝ (londonLowerBlock (P i.1) (Q i.1) (X i) u) z
  self : ∀i u z,inner ℝ u (londonExcitedBlock (Q i.1) (X i) z)=
      inner ℝ (londonExcitedBlock (Q i.1) (X i) u) z
  comm1 : ∀i j:S×Fin 3,i.1≠j.1→∀u,
      londonLowerBlock (P i.1) (Q i.1) (X i) (londonRaiseBlock (P j.1) (Q j.1) (X j) u)=
      londonRaiseBlock (P j.1) (Q j.1) (X j) (londonLowerBlock (P i.1) (Q i.1) (X i) u)
  comm2 : ∀i j:S×Fin 3,i.1≠j.1→∀u,
      londonLowerBlock (P i.1) (Q i.1) (X i) (londonExcitedBlock (Q j.1) (X j) u)=
      londonExcitedBlock (Q j.1) (X j) (londonLowerBlock (P i.1) (Q i.1) (X i) u)
  comm3 : ∀i j:S×Fin 3,i.1≠j.1→∀u,
      londonExcitedBlock (Q i.1) (X i) (londonRaiseBlock (P j.1) (Q j.1) (X j) u)=
      londonRaiseBlock (P j.1) (Q j.1) (X j) (londonExcitedBlock (Q i.1) (X i) u)

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Central physical critical dipole remainder estimate up to the
named classical Fourier/two-blob harmonic and local tensor/one-site
spectral interfaces. The bound is uniform in atom count and arbitrary
spacing, with explicit coefficient tending to zero like R^{-2}. -/
theorem actual_london_neutral_physical_dipole_remainder (hDim:Module.finrank ℝ E=3)
    (coord:E→Fin 3→ℝ)(ζ:E→ℝ)(y:S→E)(s:S→ℝ){A R g H0:ℝ}
    (hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)(hg:0<g)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hAnalytic:LondonPhysicalDipoleInputs μ coord ζ y s)
    (P Q:S→H→ₗ[ℝ]H)(X:S×Fin 3→H→ₗ[ℝ]H)(v:H)
    (hBlocks:LondonNeutralPhysicalBlocks (fun i=>A*Real.log (s i)) P Q X)
    (hGap:g*(∑i,‖Q i v‖^2)≤H0):
    let T:=londonHessianTensor coord y
    let b:=fun i:S×Fin 3=>londonLowerBlock (P i.1) (Q i.1) (X i)
    let bd:=fun i:S×Fin 3=>londonRaiseBlock (P i.1) (Q i.1) (X i)
    |(1/2:ℝ)*(∑i,∑j,T i j*inner ℝ v (X i (X j v)-(b i (b j v)+bd i (bd j v))))|≤
      (42*(256*Real.pi*(∫x,(ζ x)^2 ∂μ))*A^2/(g*R^2))*H0:=by
  let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
  have hC:0≤C:=by unfold C; have h:=integral_nonneg (fun x=>sq_nonneg (ζ x)) (μ:=μ);positivity
  have hR0:0<R:=by linarith
  have hs:∀i,0<s i:=fun i=>hR0.trans_le (hS i)
  have hσ:0≤4*A^2/R^2:=by positivity
  have H:=actual_london_nonpair_relative_bound s (fun i=>A*Real.log (s i))
    (londonHessianTensor coord y) P Q X v hC hσ hs
    (fun i=>(actual_london_log_dipole_small hA hR (hS i)).1)
    (fun i=>(actual_london_log_dipole_small hA hR (hS i)).2)
    (fun p q=>actual_london_physical_weighted_dipole μ hDim coord ζ y s hs hSep hζ hInt hAnalytic p q)
    (fun i j hij=>by simp [londonHessianTensor,hij])
    hBlocks.Pnorm hBlocks.Qnorm hBlocks.Xnorm hBlocks.partition hBlocks.parity
    hBlocks.adj hBlocks.self hBlocks.comm1 hBlocks.comm2 hBlocks.comm3
  have hG:(∑i,‖Q i v‖^2)≤H0/g:=(le_div_iff₀ hg).2 (by nlinarith only [hGap])
  have hCG:=mul_le_mul_of_nonneg_left hG (show 0≤(21/2:ℝ)*C*(4*A^2/R^2) by positivity)
  refine H.trans (hCG.trans_eq ?_)
  unfold C
  field_simp [hg.ne',hR0.ne']
  <;> ring

#print axioms actual_london_log_dipole_small
#print axioms actual_london_neutral_physical_dipole_remainder
end
end LondonLower
