import BaurActualRadialZeroExtension

/-! Globally Lipschitz, compactly supported literal zero extensions of
the explicit physical plane modes. The normalized angular phase is
regularized only inside the hole, where the radial amplitude is zero.
This verifies the pointwise vanishing boundary condition and the
Lipschitz regularity needed for the Sobolev Dirichlet-domain bridge. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate ENNReal NNReal
namespace BaurAnnulus

theorem actual_bounded_complex_mul_lipschitz (f g:ℂ→ℂ) (K L F G:ℝ≥0)
    (hf:LipschitzWith K f) (hg:LipschitzWith L g)
    (hF:∀ z,‖f z‖≤(F:ℝ)) (hG:∀ z,‖g z‖≤(G:ℝ)):
    LipschitzWith (K*G+F*L) (fun z=>f z*g z):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hf':‖f x-f y‖≤(K:ℝ)*dist x y:=by simpa [dist_eq_norm] using hf.dist_le_mul x y
  have hg':‖g x-g y‖≤(L:ℝ)*dist x y:=by simpa [dist_eq_norm] using hg.dist_le_mul x y
  rw [dist_eq_norm]
  change ‖f x*g x-f y*g y‖≤_
  rw [show f x*g x-f y*g y=(f x-f y)*g x+f y*(g x-g y) by ring]
  calc
    _≤‖(f x-f y)*g x‖+‖f y*(g x-g y)‖:=norm_add_le _ _
    _≤((K:ℝ)*dist x y)*(G:ℝ)+(F:ℝ)*((L:ℝ)*dist x y):=by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hf' (hG x) (norm_nonneg _) (by positivity))
        (mul_le_mul (hF y) hg' (norm_nonneg _) F.coe_nonneg)
    _=_:=by push_cast; ring

def actualClampedPhase (r:ℝ) (z:ℂ):ℂ:=(starRingEnd ℂ) z / ((max r ‖z‖:ℝ):ℂ)

theorem actual_clamped_phase_norm_le (r:ℝ) (hr:0<r) (z:ℂ):
    ‖actualClampedPhase r z‖≤1:=by
  unfold actualClampedPhase
  rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans_le (le_max_left _ _))]
  exact (div_le_one (hr.trans_le (le_max_left _ _))).mpr (le_max_right _ _)

theorem actual_clamped_phase_lipschitz (r:ℝ) (hr:0<r):
    ∃ K:ℝ≥0,LipschitzWith K (actualClampedPhase r):=by
  let K:ℝ≥0:=⟨2/r,by positivity⟩
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let A:=max r ‖x‖
  let C:=max r ‖y‖
  have ha:0<A:=hr.trans_le (le_max_left _ _)
  have hc:0<C:=hr.trans_le (le_max_left _ _)
  have hax:r≤A:=le_max_left _ _
  have hAy:‖y‖≤C:=le_max_right _ _
  have hAC:|C-A|≤dist x y:=by
    have hl:LipschitzWith 1 (fun z:ℂ=>max r ‖z‖):=lipschitzWith_one_norm.const_max r
    have h:=hl.dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm y x] at h
    exact h
  have haC:(A:ℂ)≠0:=by exact_mod_cast ha.ne'
  have hcC:(C:ℂ)≠0:=by exact_mod_cast hc.ne'
  rw [dist_eq_norm]
  change ‖(starRingEnd ℂ) x/(A:ℂ)-(starRingEnd ℂ) y/(C:ℂ)‖≤(K:ℝ)*dist x y
  have he:(starRingEnd ℂ) x/(A:ℂ)-(starRingEnd ℂ) y/(C:ℂ)=
      ((starRingEnd ℂ) x-(starRingEnd ℂ) y)/(A:ℂ)+
      ((starRingEnd ℂ) y/(C:ℂ))*((C:ℂ)-(A:ℂ))/(A:ℂ):=by field_simp; ring
  rw [he]
  calc
    _≤‖((starRingEnd ℂ) x-(starRingEnd ℂ) y)/(A:ℂ)‖+
      ‖((starRingEnd ℂ) y/(C:ℂ))*((C:ℂ)-(A:ℂ))/(A:ℂ)‖:=norm_add_le _ _
    _=dist x y/A+ (‖actualClampedPhase r y‖*|C-A|)/A:=by
      rw [norm_div,←map_sub,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
        norm_div,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,dist_eq_norm]
      rfl
    _≤dist x y/A+dist x y/A:=by
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ ha.le
      exact (mul_le_mul_of_nonneg_right (actual_clamped_phase_norm_le r hr y) (abs_nonneg _)).trans
        (by simpa using hAC)
    _≤dist x y/r+dist x y/r:=by
      exact add_le_add (div_le_div_of_nonneg_left dist_nonneg hr hax)
        (div_le_div_of_nonneg_left dist_nonneg hr hax)
    _=_:=by dsimp [K]; ring

theorem actual_phase_power_norm_le (r:ℝ) (hr:0<r) (m:ℕ) (z:ℂ):
    ‖(actualClampedPhase r z)^m‖≤1:=by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (actual_clamped_phase_norm_le r hr z)

theorem actual_phase_power_lipschitz (r:ℝ) (hr:0<r) (m:ℕ):
    ∃ K:ℝ≥0,LipschitzWith K (fun z=>(actualClampedPhase r z)^m):=by
  obtain ⟨L,hL⟩:=actual_clamped_phase_lipschitz r hr
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    rw [show (fun z:ℂ=>(actualClampedPhase r z)^0)=(fun _ : ℂ=>(1:ℂ)) from by funext z; simp]
    exact LipschitzWith.const (1:ℂ)
  | succ m ih =>
    obtain ⟨K,hK⟩:=ih
    refine ⟨K*1+1*L,?_⟩
    simpa only [pow_succ] using
      actual_bounded_complex_mul_lipschitz (fun z=>(actualClampedPhase r z)^m) (actualClampedPhase r)
        K L 1 1 hK hL (actual_phase_power_norm_le r hr m) (actual_clamped_phase_norm_le r hr)

def actualPlaneZeroExtension (B:ℝ) (m:ℕ) (z:ℂ):ℂ:=
    (actualRadialZeroExtension B m ‖z‖:ℂ)*(actualClampedPhase (actualRadius B a) z)^m

theorem actual_radial_zero_extension_bounded (B:ℝ) (hB:0<B) (m:ℕ):
    ∃ F:ℝ≥0,∀ r,‖actualRadialZeroExtension B m r‖≤(F:ℝ):=by
  obtain ⟨K,hK⟩:=actual_explicit_radial_closed_lipschitz B hB m
  obtain ⟨F,hF⟩:BddAbove ((fun r=>‖actualExplicitU B m r‖)''
    (Icc (actualRadius B a) (actualRadius B b))):=isCompact_Icc.bddAbove_image hK.continuousOn.norm
  refine ⟨⟨max F 0,le_max_right _ _⟩,fun r=>?_⟩
  exact le_trans (hF ⟨actualRadialClamp B r,actual_radial_clamp_mem B hB r,rfl⟩) (le_max_left _ _)

theorem actual_plane_zero_extension_lipschitz (B:ℝ) (hB:0<B) (m:ℕ):
    ∃ K:ℝ≥0,LipschitzWith K (actualPlaneZeroExtension B m):=by
  obtain ⟨KR,hR⟩:=actual_radial_zero_extension_lipschitz B hB m
  obtain ⟨F,hF⟩:=actual_radial_zero_extension_bounded B hB m
  obtain ⟨KP,hP⟩:=actual_phase_power_lipschitz (actualRadius B a)
    (actual_radius_positive B a hB a_pos) m
  have hl:LipschitzWith KR (fun z:ℂ=>(actualRadialZeroExtension B m ‖z‖:ℂ)):=by
    simpa [Function.comp_def] using
      (Complex.isometry_ofReal.lipschitz.comp (hR.comp (lipschitzWith_one_norm : LipschitzWith 1 (norm:ℂ→ℝ))))
  have hb(z:ℂ):‖(actualRadialZeroExtension B m ‖z‖:ℂ)‖≤(F:ℝ):=by simpa [Complex.norm_real] using hF ‖z‖
  exact ⟨KR*1+F*KP,actual_bounded_complex_mul_lipschitz _ _ KR KP F 1 hl hP hb
    (actual_phase_power_norm_le _ (actual_radius_positive B a hB a_pos) m)⟩

theorem actual_plane_zero_extension_inside (B:ℝ) (hB:0<B) (m:ℕ) (z:ℂ)
    (hz:z∈actualExplicitAnnulus B):actualPlaneZeroExtension B m z=actualExplicitPlaneMode B m z:=by
  have hR:‖z‖∈Ioo (actualRadius B a) (actualRadius B b):=hz
  have hn:0<‖z‖:=(actual_radius_positive B a hB a_pos).trans hR.1
  unfold actualPlaneZeroExtension actualExplicitPlaneMode actualPlaneMode actualClampedPhase
  rw [actual_radial_zero_extension_inside B m ‖z‖ ⟨hR.1.le,hR.2.le⟩,
    max_eq_right hR.1.le,actual_cartesian_phase m z (norm_pos_iff.mp hn)]

theorem actual_plane_zero_extension_outside (B:ℝ) (hB:0<B) (m:ℕ) (z:ℂ)
    (hz:z∉actualExplicitAnnulus B):actualPlaneZeroExtension B m z=0:=by
  unfold actualPlaneZeroExtension
  rw [actual_radial_zero_extension_outside B hB m ‖z‖ hz,Complex.ofReal_zero,zero_mul]

theorem actual_plane_zero_extension_compact_support (B:ℝ) (hB:0<B) (m:ℕ):
    HasCompactSupport (actualPlaneZeroExtension B m):=by
  have hs:Function.support (actualPlaneZeroExtension B m)⊆Metric.closedBall 0 (actualRadius B b):=by
    intro z hz
    by_contra hn
    have hR:¬‖z‖≤actualRadius B b:=by simpa using hn
    have hnot:z∉actualExplicitAnnulus B:=fun h=>hR (show ‖z‖<actualRadius B b from h.2).le
    exact hz (actual_plane_zero_extension_outside B hB m z hnot)
  exact (isCompact_closedBall (0:ℂ) (actualRadius B b)).of_isClosed_subset isClosed_closure (closure_minimal hs (isCompact_closedBall (0:ℂ) (actualRadius B b)).isClosed)

#print axioms BaurAnnulus.actual_bounded_complex_mul_lipschitz
#print axioms BaurAnnulus.actual_clamped_phase_norm_le
#print axioms BaurAnnulus.actual_clamped_phase_lipschitz
#print axioms BaurAnnulus.actual_phase_power_norm_le
#print axioms BaurAnnulus.actual_phase_power_lipschitz
#print axioms BaurAnnulus.actual_radial_zero_extension_bounded
#print axioms BaurAnnulus.actual_plane_zero_extension_lipschitz
#print axioms BaurAnnulus.actual_plane_zero_extension_inside
#print axioms BaurAnnulus.actual_plane_zero_extension_outside
#print axioms BaurAnnulus.actual_plane_zero_extension_compact_support
end BaurAnnulus
