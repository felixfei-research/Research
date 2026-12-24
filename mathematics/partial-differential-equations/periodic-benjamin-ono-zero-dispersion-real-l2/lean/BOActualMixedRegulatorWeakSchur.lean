import BOActualMixedRegulatorSchurData

/-! Original Lemma 1 shift-compression passage for genuine mixed
positive and zero regulator sequences, conditional only on extraction
of a weak operator limit at fixed nonreal z. Uniform moment and
nonzero denominator are consequences of actual strong core action. -/
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

theorem actual_physical_schur_family_core_uniform (a:ℂ) (ha:‖a‖<1) (d:ℕ→ℝ) (φ:ℕ→L) (ψ:L)
    (hd:Tendsto d atTop (𝓝 0)) (hφ:Tendsto φ atTop (𝓝 ψ)) (z:ℂ)
    (F:∀ j,ActualPhysicalSchurData T a ha (d j) (φ j) z) (f:D):
    ∃ C≥0,∀ j,‖(F j).A ⟨(f:H),(F j).coreIncl f.property⟩‖≤C := by
  have hC:=actual_hardy_regulator_core_convergence T atTop d φ ψ hd hφ f
  obtain ⟨C,hB⟩:=(Metric.isBounded_range_of_tendsto _ hC).exists_norm_le
  refine ⟨max C 0,le_max_right _ _,fun j=>?_⟩
  rw [(F j).coreAction]
  exact (hB _ ⟨j,rfl⟩).trans (le_max_left _ _)

theorem actual_physical_schur_family_kernel_nonzero (a:ℂ) (ha:‖a‖<1) (d:ℕ→ℝ) (φ:ℕ→L) (ψ:L)
    (hd:Tendsto d atTop (𝓝 0)) (hφ:Tendsto φ atTop (𝓝 ψ)) (z:ℂ) (hz:0<z.im)
    (F:∀ j,ActualPhysicalSchurData T a ha (d j) (φ j) z) (R:H→L[ℂ]H)
    (hR:ActualWeakOperatorConvergence atTop (fun j=>(F j).R.op) R):
    actualPair (R (actualPhysicalHardyKernel T a)) (actualPhysicalHardyKernel T a)≠0 := by
  let k:=actualPhysicalHardyKernelDomain T a ha
  obtain ⟨C,hC,hB⟩:=actual_physical_schur_family_core_uniform T a ha d φ ψ hd hφ z F k
  exact actual_variable_domain_weak_limit_diagonal_nonzero atTop (fun j=>(F j).domain) (fun j=>(F j).A)
    (fun j=>(F j).symmetry) z hz (fun j=>(F j).R) (k:H) (fun j=>(F j).coreIncl k.property)
    (actual_physical_kernel_norm T a ha) C hC hB _ (hR k k)

theorem actual_physical_schur_family_lower_perturbation_tendsto (a:ℂ) (ha:‖a‖<1) (d:ℕ→ℝ) (φ:ℕ→L)
    (hd:Tendsto d atTop (𝓝 0)) (z:ℂ)
    (F:∀ j,ActualPhysicalSchurData T a ha (d j) (φ j) z):
    Tendsto (fun j=>‖(F j).Q-(F j).R.op‖) atTop (𝓝 0) := by
  have hT:Tendsto (fun j=>d j*‖actualHardyPoissonContinuous T a ha‖/|z.im|^2) atTop (𝓝 0):=by
    simpa only [zero_mul,zero_div] using (hd.mul_const ‖actualHardyPoissonContinuous T a ha‖).div_const (|z.im|^2)
  exact squeeze_zero (fun j=>ContinuousLinearMap.opNorm_nonneg ((F j).Q-(F j).R.op)) (fun j=>(F j).perturbation) hT

theorem actual_physical_schur_family_weak_limit (a:ℂ) (ha:‖a‖<1) (d:ℕ→ℝ) (φ:ℕ→L) (ψ:L)
    (hd:Tendsto d atTop (𝓝 0)) (hφ:Tendsto φ atTop (𝓝 ψ)) (z:ℂ) (hz:0<z.im)
    (F:∀ j,ActualPhysicalSchurData T a ha (d j) (φ j) z) (R:H→L[ℂ]H)
    (hR:ActualWeakOperatorConvergence atTop (fun j=>(F j).R.op) R) (f g:H):
    let B:=actualHardyCircleBlaschke T a
    let k:=actualPhysicalHardyKernel T a
    actualPair (R (B f)) (B g)=actualPair (R f) g+
      actualPair (R (B f)) k*actualPair (R k) (B g)/(actualPair (R k) k) := by
  intro B k
  exact actual_weak_compression_limit atTop (fun j=>(F j).R.op) (fun j=>(F j).Q)
    R B k hR (actual_physical_schur_family_lower_perturbation_tendsto T a ha d φ hd z F)
    (actual_physical_schur_family_kernel_nonzero T a ha d φ ψ hd hφ z hz F R hR)
    (fun j=>(F j).schur) f g

theorem actual_mixed_regulator_weak_physical_schur (a:ℂ) (ha:‖a‖<1) (d:ℕ→ℝ) (φ:ℕ→L) (ψ:L)
    (hd:Tendsto d atTop (𝓝 0)) (hφ:Tendsto φ atTop (𝓝 ψ))
    (hReal:∀ j,∀ᵐ x∂μ,conj (φ j x)=φ j x)
    (hCase:∀ j,0<d j ∨ (d j=0 ∧ ∃ M≥0,∀ᵐ x∂μ,‖φ j x‖≤M))
    (z:ℂ) (hz:0<z.im) (R:H→L[ℂ]H)
    (hR:ActualWeakOperatorConvergence atTop
      (fun j=>(actualPhysicalSchurData T a ha (d j) (φ j) (hReal j) (hCase j) z hz.ne').R.op) R) (f g:H):
    let B:=actualHardyCircleBlaschke T a
    let k:=actualPhysicalHardyKernel T a
    actualPair (R (B f)) (B g)=actualPair (R f) g+
      actualPair (R (B f)) k*actualPair (R k) (B g)/(actualPair (R k) k) :=
  actual_physical_schur_family_weak_limit T a ha d φ ψ hd hφ z hz _ R hR f g

#print axioms BOActual.actual_physical_schur_family_core_uniform
#print axioms BOActual.actual_physical_schur_family_kernel_nonzero
#print axioms BOActual.actual_physical_schur_family_lower_perturbation_tendsto
#print axioms BOActual.actual_physical_schur_family_weak_limit
#print axioms BOActual.actual_mixed_regulator_weak_physical_schur
end BOActual
