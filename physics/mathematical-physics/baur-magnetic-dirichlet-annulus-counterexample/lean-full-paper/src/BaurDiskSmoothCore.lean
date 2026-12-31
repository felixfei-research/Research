import BaurDiskSignedPhysicalComparator

/-! The regular Fourier-sector core on the actual physical disk:
complex angular modes are explicit smooth Cartesian polynomial
profiles, their norm and magnetic components genuinely L², all
distinct labels cross-orthogonal, and the two nodal constraints are
exactly the only ones needed for the lower comparison. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal ComplexConjugate Topology
namespace BaurAnnulus

def ActualDiskComplexCore (v:ℝ→ℂ):Prop:=
  ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ ∀ x≥3,v x=0

theorem actual_disk_complex_U_eq (B:ℝ) (m:ℕ) (v:ℝ→ℂ) (r:ℝ):
    actualDiskComplexU B m v r=(actualG B m r:ℂ)*v (actualX B r):=by
  apply Complex.ext <;> simp [actualDiskComplexU,actualRadialTrial,actualDiskComplexRe,
    actualDiskComplexIm,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]

theorem actual_disk_positive_mode_cartesian (B:ℝ) (m:ℕ) (v:ℝ→ℂ) (z:ℂ):
    actualDiskPhysicalMode B (m:ℤ) v z=
      ((starRingEnd ℂ) z)^m*(Real.exp (-B*Complex.normSq z/4):ℂ)*v (B*Complex.normSq z/2):=by
  unfold actualDiskPhysicalMode actualPlaneMode
  simp only [Int.natAbs_natCast]
  rw [actual_disk_complex_U_eq]
  by_cases hz:z=0
  · subst z
    cases m <;> simp [actualG,actualX,actualAngularPhase,pow_succ]
  · rw [actual_cartesian_phase m z hz,←Complex.sq_norm]
    unfold actualG actualX
    rw [div_pow]
    push_cast
    have hn:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp <;> ring

theorem actual_disk_negative_mode_cartesian (B:ℝ) (m:ℕ) (v:ℝ→ℂ) (z:ℂ):
    actualDiskPhysicalMode B (-(m:ℤ)) v z=
      z^m*(Real.exp (-B*Complex.normSq z/4):ℂ)*v (B*Complex.normSq z/2):=by
  unfold actualDiskPhysicalMode actualPlaneMode
  simp only [Int.natAbs_neg,Int.natAbs_natCast]
  rw [actual_disk_complex_U_eq,actual_angular_phase_neg_conjugate]
  by_cases hz:z=0
  · subst z
    cases m <;> simp [actualG,actualX,actualAngularPhase,pow_succ]
  · rw [actual_cartesian_phase m z hz,map_pow,map_div₀,Complex.conj_conj,Complex.conj_ofReal,
      ←Complex.sq_norm]
    unfold actualG actualX
    rw [div_pow]
    push_cast
    have hn:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp <;> ring

theorem actual_disk_mode_cartesian (B:ℝ) (m:ℤ) (v:ℝ→ℂ) (z:ℂ):
    actualDiskPhysicalMode B m v z=
      (if m<0 then z^m.natAbs else ((starRingEnd ℂ) z)^m.natAbs)*
        (Real.exp (-B*Complex.normSq z/4):ℂ)*v (B*Complex.normSq z/2):=by
  cases m with
  | ofNat k=>simpa using actual_disk_positive_mode_cartesian B k v z
  | negSucc k =>
    rw [show Int.negSucc k=-(↑(k+1):ℤ) by omega]
    have hn:-(↑(k+1):ℤ)<0:=by omega
    simp only [if_pos hn,Int.natAbs_neg,Int.natAbs_natCast]
    exact actual_disk_negative_mode_cartesian B (k+1) v z

theorem actual_disk_mode_contDiff (B:ℝ) (m:ℤ) (v:ℝ→ℂ) {n:WithTop ℕ∞}
    (hv:ContDiff ℝ n v):ContDiff ℝ n (actualDiskPhysicalMode B m v):=by
  have hEq:actualDiskPhysicalMode B m v=
    (fun z=>(if m<0 then z^m.natAbs else ((starRingEnd ℂ) z)^m.natAbs)*
      (Real.exp (-B*Complex.normSq z/4):ℂ)*v (B*Complex.normSq z/2)):=funext (actual_disk_mode_cartesian B m v)
  rw [hEq]
  have hnorm:ContDiff ℝ n Complex.normSq:=by
    rw [show Complex.normSq=(fun z:ℂ=>z.re*z.re+z.im*z.im) from funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hP:ContDiff ℝ n (fun z:ℂ=>if m<0 then z^m.natAbs else ((starRingEnd ℂ) z)^m.natAbs):=by
    by_cases hh:m<0
    · simpa only [if_pos hh] using (contDiff_id.pow m.natAbs : ContDiff ℝ n (fun z:ℂ=>z^m.natAbs))
    · simp only [if_neg hh]
      exact Complex.conjCLE.contDiff.pow _
  have he:ContDiff ℝ n (fun z:ℂ=>(Real.exp (-B*Complex.normSq z/4):ℂ)):=by
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (by fun_prop))
  have hX:ContDiff ℝ n (fun z:ℂ=>B*Complex.normSq z/2):=by fun_prop
  exact (hP.mul he).mul (hv.comp hX)

theorem actual_disk_mode_outside (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ActualDiskComplexCore v) (z:ℂ) (hz:z∉actualDiskDomain B):
    actualDiskPhysicalMode B m v z=0:=by
  unfold actualDiskPhysicalMode actualPlaneMode
  rw [actual_disk_complex_U_eq]
  have hr:actualRadius B 3≤‖z‖:=by
    have hh:¬‖z‖<actualRadius B 3:=by simpa [actualDiskDomain,Metric.mem_ball,dist_zero_right] using hz
    exact le_of_not_gt hh
  have hx:=actual_X_monotone B hB (show actualRadius B 3∈Ici 0 from
    (actual_radius_positive B 3 hB (by norm_num)).le) (show ‖z‖∈Ici 0 from norm_nonneg z) hr
  rw [actual_X_radius B 3 hB (by norm_num)] at hx
  rw [hv.2.2 _ hx,mul_zero,zero_mul]

theorem actual_disk_mode_compact_support (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ActualDiskComplexCore v):HasCompactSupport (actualDiskPhysicalMode B m v):=by
  have hs:Function.support (actualDiskPhysicalMode B m v)⊆Metric.closedBall 0 (actualRadius B 3):=by
    intro z hz
    by_contra hn
    have hn':z∉actualDiskDomain B:=fun h=>hn (Metric.ball_subset_closedBall h)
    exact hz (actual_disk_mode_outside B hB m v hv z hn')
  have hc:=isCompact_closedBall (0:ℂ) (actualRadius B 3)
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal hs hc.isClosed)

theorem actual_disk_mode_memLp (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ActualDiskComplexCore v):
    MemLp (actualDiskPhysicalMode B m v) 2 (actualDiskMeasure B):=by
  have hf:MemLp (actualDiskPhysicalMode B m v) 2 volume:=
    (actual_disk_mode_contDiff B m v hv.1).continuous.memLp_of_hasCompactSupport
      (actual_disk_mode_compact_support B hB m v hv)
  exact MemLp.mono_measure Measure.restrict_le_self hf

theorem actual_disk_magnetic_memLp (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ActualDiskComplexCore v) (q:ℂ):
    MemLp (fun z=>actualMagneticDirectional B (actualDiskPhysicalMode B m v) z q)
      2 (actualDiskMeasure B):=by
  let f:=actualDiskPhysicalMode B m v
  have hC:ContDiff ℝ 2 f:=actual_disk_mode_contDiff B m v hv.1
  have hcomp:HasCompactSupport f:=actual_disk_mode_compact_support B hB m v hv
  have hDer:Continuous (fun z=>fderiv ℝ f z q):=
    (hC.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  let A:=fun z:ℂ=>((B/2*(z.re*q.im-z.im*q.re):ℝ):ℂ)
  have hA:Continuous A:=by unfold A; fun_prop
  have hM:Continuous (fun z=>-Complex.I*(fderiv ℝ f z q)+A z*f z):=
    (continuous_const.mul hDer).add (hA.mul hC.continuous)
  have hMS:HasCompactSupport (fun z=>-Complex.I*(fderiv ℝ f z q)+A z*f z):=
    ((hcomp.fderiv_apply ℝ q).mul_left (f:=fun _=>-Complex.I)).add
      (hcomp.mul_left (f:=A))
  have hf:MemLp (fun z=>-Complex.I*(fderiv ℝ f z q)+A z*f z) 2 volume:=
    hM.memLp_of_hasCompactSupport hMS
  exact MemLp.mono_measure Measure.restrict_le_self hf

theorem actual_disk_mass_cross_integrable (B:ℝ) (hB:0<B) (m n:ℤ) (v w:ℝ→ℂ)
    (hv:ActualDiskComplexCore v) (hw:ActualDiskComplexCore w):
    Integrable (fun z=>(starRingEnd ℂ) (actualDiskPhysicalMode B m v z)*actualDiskPhysicalMode B n w z)
      (actualDiskMeasure B):=
  actual_complex_cross_integrable (actual_disk_mode_memLp B hB m v hv) (actual_disk_mode_memLp B hB n w hw)

theorem actual_disk_magnetic_cross_integrable (B:ℝ) (hB:0<B) (m n:ℤ) (v w:ℝ→ℂ)
    (hv:ActualDiskComplexCore v) (hw:ActualDiskComplexCore w):
    Integrable (actualMagneticCross B (actualDiskPhysicalMode B m v) (actualDiskPhysicalMode B n w))
      (actualDiskMeasure B):=
  (actual_complex_cross_integrable (actual_disk_magnetic_memLp B hB m v hv 1)
    (actual_disk_magnetic_memLp B hB n w hw 1)).add
      (actual_complex_cross_integrable (actual_disk_magnetic_memLp B hB m v hv Complex.I)
        (actual_disk_magnetic_memLp B hB n w hw Complex.I))

theorem actual_disk_mass_cross_orthogonal (B:ℝ) (m n:ℤ) (hmn:m≠n) (v w:ℝ→ℂ):
    (∫ z,(starRingEnd ℂ) (actualDiskPhysicalMode B m v z)*actualDiskPhysicalMode B n w z
    ∂actualDiskMeasure B)=0:=by
  unfold actualDiskMeasure
  rw [←setIntegral_congr_set (f:=fun z=>(starRingEnd ℂ) (actualDiskPhysicalMode B m v z)*actualDiskPhysicalMode B n w z)
    (actual_disk_domain_ae B)]
  exact actual_plane_orthogonal 0 (actualRadius B 3) le_rfl m n hmn
    (actualDiskComplexU B m.natAbs v) (actualDiskComplexU B n.natAbs w)

theorem actual_disk_magnetic_cross_orthogonal (B:ℝ) (m n:ℤ) (hmn:m≠n) (v w:ℝ→ℂ)
    (hv:ContDiff ℝ 1 v) (hw:ContDiff ℝ 1 w):
    (∫ z,actualMagneticCross B (actualDiskPhysicalMode B m v) (actualDiskPhysicalMode B n w) z
      ∂actualDiskMeasure B)=0:=by
  unfold actualDiskMeasure
  rw [←setIntegral_congr_set (f:=actualMagneticCross B (actualDiskPhysicalMode B m v) (actualDiskPhysicalMode B n w))
    (actual_disk_domain_ae B)]
  exact actual_signed_plane_magnetic_orthogonal B 0 (actualRadius B 3) 0 le_rfl m n hmn
    (actualDiskComplexU B m.natAbs v) (actualDiskComplexU B n.natAbs w)
    (actualDiskComplexD B m.natAbs v) (actualDiskComplexD B n.natAbs w)
    (fun r hr _=>actual_disk_complex_U_derivative B m.natAbs v hv r hr.1)
    (fun r hr _=>actual_disk_complex_U_derivative B n.natAbs w hw r hr.1)

theorem actual_disk_projection_compact_support (v:ℝ→ℂ) (h:HasCompactSupport v) (P:ℂ→L[ℝ]ℝ):
    HasCompactSupport (fun x=>P (v x)):=by
  have hs:Function.support (fun x=>P (v x))⊆Function.support v:=by
    intro x hx
    by_contra hn
    exact hx (by simp [Function.notMem_support.mp hn])
  exact h.of_isClosed_subset isClosed_closure (closure_mono hs)

theorem actual_disk_nonnegative_mode_constrained_lower (B:ℝ) (hB:0<B) (m:ℤ) (hm:0≤m) (v:ℝ→ℂ)
    (hv:ActualDiskComplexCore v) (hpin:m.natAbs<2→v (actualDiskNode m.natAbs)=0):
    3*B*actualDiskModeMass B m v≤actualDiskModeEnergy B m v:=by
  have hR:ActualDiskSmoothConstrained m.natAbs (actualDiskComplexRe v):=
    ⟨(actual_disk_complex_projection_contDiff v hv.1).1,
      actual_disk_projection_compact_support v hv.2.1 Complex.reCLM,
      fun x hx=>by simp [actualDiskComplexRe,hv.2.2 x hx],
      fun hx=>by simp [actualDiskComplexRe,hpin hx]⟩
  have hI:ActualDiskSmoothConstrained m.natAbs (actualDiskComplexIm v):=
    ⟨(actual_disk_complex_projection_contDiff v hv.1).2,
      actual_disk_projection_compact_support v hv.2.1 Complex.imCLM,
      fun x hx=>by simp [actualDiskComplexIm,hv.2.2 x hx],
      fun hx=>by simp [actualDiskComplexIm,hpin hx]⟩
  have hq:actualDiskComplexN m.natAbs v≤actualDiskComplexQ m.natAbs v:=
    add_le_add (actual_disk_all_constrained_sectors _ _ hR) (actual_disk_all_constrained_sectors _ _ hI)
  have hv₁:ContDiff ℝ 1 v:=hv.1.of_le (by norm_num)
  have hout:=hv.2.2 3 le_rfl
  rw [actual_disk_mode_mass_formula B hB m v hv₁ hout,
    actual_disk_mode_energy_formula B hB m v hv₁ hout]
  rw [show actualDiskSectorShift B m=0 from if_neg (not_lt_of_ge hm),add_zero]
  have h:=mul_le_mul_of_nonneg_left hq (show 0≤2*B by positivity)
  have h':3*B*actualDiskComplexN m.natAbs v≤B*actualDiskComplexN m.natAbs v+
    2*B*actualDiskComplexQ m.natAbs v:=by linarith
  have h'' := mul_le_mul_of_nonneg_left h' (show 0≤2*Real.pi*((2/B)^m.natAbs/B) by positivity)
  convert h'' using 1 <;> ring

theorem actual_disk_all_signed_modes_constrained_lower (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ActualDiskComplexCore v) (h0:m=0→v 1=0) (h1:m=1→v 2=0):
    3*B*actualDiskModeMass B m v≤actualDiskModeEnergy B m v:=by
  by_cases hm:m<0
  · exact actual_disk_negative_mode_lower B hB m hm v (hv.1.of_le (by norm_num)) (hv.2.2 3 le_rfl)
  · have hm0:0≤m:=le_of_not_gt hm
    apply actual_disk_nonnegative_mode_constrained_lower B hB m hm0 v hv
    intro hk
    have hcast:(m.natAbs:ℤ)=m:=Int.natAbs_of_nonneg hm0
    have hm':m=0∨m=1:=by omega
    rcases hm' with h|h
    · subst m
      simpa [actualDiskNode] using h0 rfl
    · subst m
      convert h1 rfl using 1 <;> norm_num [actualDiskNode]

#print axioms BaurAnnulus.actual_disk_complex_U_eq
#print axioms BaurAnnulus.actual_disk_positive_mode_cartesian
#print axioms BaurAnnulus.actual_disk_negative_mode_cartesian
#print axioms BaurAnnulus.actual_disk_mode_cartesian
#print axioms BaurAnnulus.actual_disk_mode_contDiff
#print axioms BaurAnnulus.actual_disk_mode_outside
#print axioms BaurAnnulus.actual_disk_mode_compact_support
#print axioms BaurAnnulus.actual_disk_mode_memLp
#print axioms BaurAnnulus.actual_disk_magnetic_memLp
#print axioms BaurAnnulus.actual_disk_mass_cross_integrable
#print axioms BaurAnnulus.actual_disk_magnetic_cross_integrable
#print axioms BaurAnnulus.actual_disk_mass_cross_orthogonal
#print axioms BaurAnnulus.actual_disk_magnetic_cross_orthogonal
#print axioms BaurAnnulus.actual_disk_projection_compact_support
#print axioms BaurAnnulus.actual_disk_nonnegative_mode_constrained_lower
#print axioms BaurAnnulus.actual_disk_all_signed_modes_constrained_lower
end BaurAnnulus
