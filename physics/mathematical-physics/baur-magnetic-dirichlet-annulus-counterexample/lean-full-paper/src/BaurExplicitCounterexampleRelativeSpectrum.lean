import BaurDiskFiniteFourierCore

/-! The disk codimension-two argument on the actual finite smooth
Fourier core, and the explicit annular counterexample relative to the
standard spectral-domain realization. All physical trial construction,
weak zero-extension gradients, uniform strict upper ceiling, radial
and signed angular disk lower estimates, and the two-pin finite
dimensional linear algebra are internal theorems. The remaining
classical smooth-core density/Rayleigh–Ritz realization is a named
external bridge, not silently assumed as the desired comparison. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ENNReal BigOperators ComplexConjugate
namespace BaurAnnulus
variable {ι:Type*} [Fintype ι]

def actualDiskPinMap (label:ι→ℤ): (ι→ℝ→ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v:=(∑ i,if label i=0 then v i 1 else 0,∑ i,if label i=1 then v i 2 else 0)
  map_add' v w:=by
    apply Prod.ext
    · change (∑ i,if label i=0 then (v+w) i 1 else 0)=
        (∑ i,if label i=0 then v i 1 else 0)+(∑ i,if label i=0 then w i 1 else 0)
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
    · change (∑ i,if label i=1 then (v+w) i 2 else 0)=
        (∑ i,if label i=1 then v i 2 else 0)+(∑ i,if label i=1 then w i 2 else 0)
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
  map_smul' a v:=by
    apply Prod.ext
    · change (∑ i,if label i=0 then (a • v) i 1 else 0)=
        a*(∑ i,if label i=0 then v i 1 else 0)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
    · change (∑ i,if label i=1 then (a • v) i 2 else 0)=
        a*(∑ i,if label i=1 then v i 2 else 0)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp

theorem actual_disk_pin_kernel_conditions (label:ι→ℤ) (hl:Function.Injective label)
    (v:ι→ℝ→ℂ) (hv:actualDiskPinMap label v=0):
    (∀ i,label i=0→v i 1=0)∧(∀ i,label i=1→v i 2=0):=by
  classical
  have h0:=congrArg Prod.fst hv
  have h1:=congrArg Prod.snd hv
  change (∑ i,if label i=0 then v i 1 else 0)=0 at h0
  change (∑ i,if label i=1 then v i 2 else 0)=0 at h1
  constructor
  · intro i hi
    rw [Finset.sum_eq_single i] at h0
    · simpa [hi] using h0
    · intro j hj hji
      have hn:label j≠0:=fun he=>hji (hl (he.trans hi.symm))
      simp [hn]
    · simp
  · intro i hi
    rw [Finset.sum_eq_single i] at h1
    · simpa [hi] using h1
    · intro j hj hji
      have hn:label j≠1:=fun he=>hji (hl (he.trans hi.symm))
      simp [hn]
    · simp

theorem actual_disk_dimension_three_pin_kernel (label:ι→ℤ)
    (S:Submodule ℂ (ι→ℝ→ℂ)) (hS:Module.finrank ℂ S=3):
    ∃ v∈S,v≠0∧actualDiskPinMap label v=0:=by
  classical
  let P:S→ₗ[ℂ] (ℂ × ℂ):=(actualDiskPinMap label).comp S.subtype
  by_contra h
  have hI:Function.Injective P:=by
    apply (injective_iff_map_eq_zero P).mpr
    intro x hx
    by_contra hn
    have hne:(x:ι→ℝ→ℂ)≠0:=by
      intro he
      exact hn (Subtype.ext he)
    exact h ⟨(x:ι→ℝ→ℂ),x.property,hne,hx⟩
  have hr:=LinearMap.finrank_range_of_inj hI
  have hle:=Submodule.finrank_le (LinearMap.range P)
  have hdim:Module.finrank ℂ (ℂ × ℂ)=2:=by simp
  rw [hr,hS,hdim] at hle
  omega

theorem actual_disk_three_dimensional_smooth_core (B:ℝ) (hB:0<B) (label:ι→ℤ)
    (hl:Function.Injective label) (S:Submodule ℂ (ι→ℝ→ℂ)) (hS:Module.finrank ℂ S=3)
    (hcore:∀ v∈S,∀ i,ActualDiskComplexCore (v i)):
    ∃ v∈S,v≠0∧
      3*B*actualDiskFiniteMass B label v≤actualDiskFiniteEnergy B label v:=by
  obtain ⟨v,hv,hne,hn⟩:=actual_disk_dimension_three_pin_kernel label S hS
  have hpin:=actual_disk_pin_kernel_conditions label hl v hn
  exact ⟨v,hv,hne,actual_disk_finite_constrained_lower B hB label hl v (hcore v hv) hpin.1 hpin.2⟩

/-- Standard spectral-core realization for the third disk eigenvalue:
if it lies below any real threshold, the smooth finite Fourier form
core contains a three-dimensional strict Rayleigh subspace below that
threshold. This is a density/min–max input, not a special assertion at
the desired threshold 3B. -/
def ActualDiskSpectralCoreBridge (B ell3:ℝ):Prop:=
  ∀ γ:ℝ,ell3<γ→∃ N:ℕ,∃ label:Fin N→ℤ,∃ S:Submodule ℂ (Fin N→ℝ→ℂ),
    Function.Injective label ∧ Module.finrank ℂ S=3 ∧
      (∀ v∈S,∀ i,ActualDiskComplexCore (v i)) ∧
      (∀ v∈S,v≠0→actualDiskFiniteEnergy B label v<γ*actualDiskFiniteMass B label v)

theorem actual_disk_spectral_lower (B:ℝ) (hB:0<B) (ell3:ℝ)
    (hCore:ActualDiskSpectralCoreBridge B ell3):3*B≤ell3:=by
  by_contra! hlt
  obtain ⟨N,label,S,hl,hS,hcore,hstrict⟩:=hCore (3*B) hlt
  obtain ⟨v,hv,hne,hbound⟩:=actual_disk_three_dimensional_smooth_core B hB label hl S hS hcore
  exact (not_lt_of_ge hbound) (hstrict v hv hne)

theorem actual_disk_area (B:ℝ) (hB:0<B):
    (volume:Measure ℂ).real (actualDiskDomain B)=6*Real.pi/B:=by
  let R:=actualRadius B 3
  have hR:0<R:=actual_radius_positive B 3 hB (by norm_num)
  have h:=actual_plane_norm_real 0 R le_rfl 0 (fun _=>1)
  have hconst:(fun z:ℂ=>‖actualPlaneMode 0 (fun _=>((1:ℝ):ℂ)) z‖^2)=(fun _=>(1:ℝ)):=by
    funext z
    simp [actualPlaneMode,actualAngularPhase]
  simp only [Nat.cast_zero] at h
  rw [hconst] at h
  simp only [one_pow,one_mul,MeasureTheory.integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] at h
  change (volume:Measure ℂ).real (actualAnnulus 0 R)=_ at h
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hR.le,integral_id] at h
  have harea:(volume:Measure ℂ).real (actualAnnulus 0 R)=(volume:Measure ℂ).real (actualDiskDomain B):=
    congrArg ENNReal.toReal (measure_congr (actual_disk_domain_ae B))
  rw [←harea,h]
  have hR2:R^2=2*3/B:=by unfold R actualRadius; rw [Real.sq_sqrt (by positivity)]
  rw [hR2]
  ring

theorem actual_disk_unit_area:(volume:Measure ℂ).real (actualDiskDomain (6*Real.pi))=1:=by
  rw [actual_disk_area _ (by positivity)]
  exact div_self (by positivity)

/-- Explicit threshold counterexample, relative to the two named
classical realization bridges. These bridges express the standard
weak H¹ zero-extension identification and Rayleigh–Ritz inequality
on the annulus, and finite smooth Fourier-core min–max approximation
on the disk. No inequality comparing the two domains is assumed. -/
theorem actual_explicit_baur_counterexample_relative_spectrum (ellAnn ellDisk:ℝ)
    (hAnn:∀ γ:ℝ,ActualDirichletTrialUpper (6*Real.pi) γ→ellAnn≤γ)
    (hDisk:ActualDiskSpectralCoreBridge (6*Real.pi) ellDisk):
    (volume:Measure ℂ).real (actualExplicitAnnulus (6*Real.pi))=1 ∧
    (volume:Measure ℂ).real (actualDiskDomain (6*Real.pi))=1 ∧ ellAnn<ellDisk:=by
  exact ⟨actual_explicit_annulus_unit_area,actual_disk_unit_area,
    (actual_explicit_annulus_spectral_upper (6*Real.pi) (by positivity) ellAnn hAnn).trans_le
      (actual_disk_spectral_lower (6*Real.pi) (by positivity) ellDisk hDisk)⟩

#print axioms BaurAnnulus.actual_disk_pin_kernel_conditions
#print axioms BaurAnnulus.actual_disk_dimension_three_pin_kernel
#print axioms BaurAnnulus.actual_disk_three_dimensional_smooth_core
#print axioms BaurAnnulus.actual_disk_spectral_lower
#print axioms BaurAnnulus.actual_disk_area
#print axioms BaurAnnulus.actual_disk_unit_area
#print axioms BaurAnnulus.actual_explicit_baur_counterexample_relative_spectrum
end BaurAnnulus
