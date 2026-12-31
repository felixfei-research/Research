import BaurGeneralPhysicalRadialTrial

/-! Arbitrary positive-radius annular radial trial, including the
general eigenfunction cutoffs, as a literal globally Lipschitz,
compactly supported planar zero extension. No boundary trace or
regularity is assumed for the constructed physical state. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology ComplexConjugate
namespace BaurAnnulus

theorem actual_general_radial_closed_lipschitz (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (hu:1≤u):
    ∃ K:ℝ≥0,LipschitzOnWith K (actualGeneralPhysicalU B m α u nu E)
      (Icc (actualRadius B α) (actualRadius B u)):=by
  let s:=actualGeneralCutoffSeam m α
  have hs:=actual_general_cutoff_seam_bounds m α hα hsmall
  have hsp:0<s:=hα.trans_le hs.1
  have hsu:s≤u:=hs.2.trans hu
  have hsub:Icc s u⊆Icc 0 u:=fun x hx=>⟨hsp.le.trans hx.1,hx.2⟩
  have hd:=actual_general_left_data m α u nu E hα hsmall hu
  obtain ⟨KL,hL⟩:=actual_branch_radial_lipschitz B m hB
    (actualGeneralLeftV m α u nu E) (actualGeneralLeftD m α u nu E) α s hα hs.1 hd.1 hd.2.1 hd.2.2
  obtain ⟨KR,hR⟩:=actual_branch_radial_lipschitz B m hB E.v E.dv s u hsp hsu
    (fun x hx=>E.deriv_v x (hsub hx)) (E.cont_v.mono hsub) (E.cont_dv.mono hsub)
  have hl:=actual_radius_monotone B hB hs.1
  have hr:=actual_radius_monotone B hB hsu
  have hLeft:EqOn (actualGeneralPhysicalU B m α u nu E)
      (actualRadialTrial B m (actualGeneralLeftV m α u nu E)) (Icc (actualRadius B α) (actualRadius B s)):=by
    intro r hr'
    have hi:=actual_X_radial_image B α s hB hα hs.1
    rw [uIcc_of_le hl] at hi
    have hx:actualX B r∈Icc α s:=hi ⟨r,hr',rfl⟩
    simp [actualGeneralPhysicalU,actualRadialTrial,actualGeneralLeftV,
      actual_general_profile_left m α u nu E hα hsmall _ hx]
  have hRight:EqOn (actualGeneralPhysicalU B m α u nu E)
      (actualRadialTrial B m E.v) (Icc (actualRadius B s) (actualRadius B u)):=by
    intro r hr'
    have hi:=actual_X_radial_image B s u hB hsp hsu
    rw [uIcc_of_le hr] at hi
    have hx:actualX B r∈Icc s u:=hi ⟨r,hr',rfl⟩
    simp [actualGeneralPhysicalU,actualRadialTrial,actual_general_profile_right m α u nu E _ hx.1]
  refine ⟨max KL KR,actual_radial_glue_lipschitz _ _ _ _ hl hr KL KR ?_ ?_⟩
  · intro r hr t ht
    rw [hLeft hr,hLeft ht]
    exact hL hr ht
  · intro r hr t ht
    rw [hRight hr,hRight ht]
    exact hR hr ht

/-- Generic radial data, not tied to n=3 or a common seam. -/
structure ActualCompactRadialTrial (l u seam:ℝ) where
  U:ℝ→ℝ
  D:ℝ→ℝ
  lipschitz:∃ K:ℝ≥0,LipschitzOnWith K U (Icc l u)
  zeroL:U l=0
  zeroR:U u=0
  derivative:∀ r∈Ioo l u,r≠seam→HasDerivAt U (D r) r

def actualGeneralCompactRadial (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (hu:1≤u):
    ActualCompactRadialTrial (actualRadius B α) (actualRadius B u) (actualRadius B (actualGeneralCutoffSeam m α)) where
  U:=actualGeneralPhysicalU B m α u nu E
  D:=actualGeneralPhysicalD B m α u nu E
  lipschitz:=actual_general_radial_closed_lipschitz B hB m α u nu E hα hsmall hu
  zeroL:=(actual_general_physical_radial_endpoints B hB m α u nu E hα hsmall hu).1
  zeroR:=(actual_general_physical_radial_endpoints B hB m α u nu E hα hsmall hu).2
  derivative:=actual_general_physical_radial_derivative B hB m α u nu E hα hsmall hu

def actualGenericRadialClamp (l u r:ℝ):ℝ:=max l (min u r)
def actualGenericRadialZero {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam) (r:ℝ):ℝ:=
  A.U (actualGenericRadialClamp l u r)

theorem actual_generic_radial_clamp_mem (l u r:ℝ) (hlu:l≤u):actualGenericRadialClamp l u r∈Icc l u:=
  ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩

theorem actual_generic_radial_zero_lipschitz {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam) (hlu:l≤u):
    ∃ K:ℝ≥0,LipschitzWith K (actualGenericRadialZero A):=by
  obtain ⟨K,hK⟩:=A.lipschitz
  have hc:LipschitzWith 1 (actualGenericRadialClamp l u):=(LipschitzWith.id.const_min u).const_max l
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  exact (hK.dist_le_mul _ (actual_generic_radial_clamp_mem l u x hlu) _ (actual_generic_radial_clamp_mem l u y hlu)).trans
    (mul_le_mul_of_nonneg_left (by simpa using hc.dist_le_mul x y) K.coe_nonneg)

theorem actual_generic_radial_zero_bounded {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam) (hlu:l≤u):
    ∃ F:ℝ≥0,∀ r,‖actualGenericRadialZero A r‖≤(F:ℝ):=by
  obtain ⟨K,hK⟩:=A.lipschitz
  obtain ⟨F,hF⟩:BddAbove ((fun r=>‖A.U r‖)'' (Icc l u)):=isCompact_Icc.bddAbove_image hK.continuousOn.norm
  refine ⟨⟨max F 0,le_max_right _ _⟩,fun r=>?_⟩
  exact (hF ⟨actualGenericRadialClamp l u r,actual_generic_radial_clamp_mem l u r hlu,rfl⟩).trans (le_max_left _ _)

theorem actual_generic_radial_zero_inside {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam) (r:ℝ)
    (hr:r∈Icc l u):actualGenericRadialZero A r=A.U r:=by
  simp [actualGenericRadialZero,actualGenericRadialClamp,min_eq_right hr.2,max_eq_right hr.1]

theorem actual_generic_radial_zero_outside {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam) (hlu:l≤u)
    (r:ℝ) (hr:r∉Ioo l u):actualGenericRadialZero A r=0:=by
  simp only [mem_Ioo,not_and_or,not_lt] at hr
  rcases hr with hl|hu
  · simp only [actualGenericRadialZero,actualGenericRadialClamp,min_eq_right (hl.trans hlu),max_eq_left hl]
    exact A.zeroL
  · simp only [actualGenericRadialZero,actualGenericRadialClamp,min_eq_left hu,max_eq_right hlu]
    exact A.zeroR

def actualGenericPlaneMode {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam) (m:ℕ):ℂ→ℂ:=
  actualPlaneMode (m:ℤ) (fun r=>(A.U r:ℂ))

def actualGenericPlaneZero {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam) (m:ℕ) (z:ℂ):ℂ:=
  (actualGenericRadialZero A ‖z‖:ℂ)*(actualClampedPhase l z)^m

theorem actual_generic_plane_zero_lipschitz {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (hlu:l≤u) (m:ℕ):∃ K:ℝ≥0,LipschitzWith K (actualGenericPlaneZero A m):=by
  obtain ⟨KR,hR⟩:=actual_generic_radial_zero_lipschitz A hlu
  obtain ⟨F,hF⟩:=actual_generic_radial_zero_bounded A hlu
  obtain ⟨KP,hP⟩:=actual_phase_power_lipschitz l hl m
  have hL:LipschitzWith KR (fun z:ℂ=>(actualGenericRadialZero A ‖z‖:ℂ)):=by
    simpa [Function.comp_def] using
      (Complex.isometry_ofReal.lipschitz.comp (hR.comp (lipschitzWith_one_norm:LipschitzWith 1 (norm:ℂ→ℝ))))
  have hb(z:ℂ):‖(actualGenericRadialZero A ‖z‖:ℂ)‖≤(F:ℝ):=by simpa [Complex.norm_real] using hF ‖z‖
  exact ⟨KR*1+F*KP,actual_bounded_complex_mul_lipschitz _ _ KR KP F 1 hL hP hb (actual_phase_power_norm_le l hl m)⟩

theorem actual_generic_plane_zero_inside {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (m:ℕ) (z:ℂ) (hz:z∈actualAnnulus l u):actualGenericPlaneZero A m z=actualGenericPlaneMode A m z:=by
  have hR:‖z‖∈Ioo l u:=hz
  have hn:0<‖z‖:=hl.trans hR.1
  unfold actualGenericPlaneZero actualGenericPlaneMode actualPlaneMode actualClampedPhase
  rw [actual_generic_radial_zero_inside A ‖z‖ ⟨hR.1.le,hR.2.le⟩,max_eq_right hR.1.le,
    actual_cartesian_phase m z (norm_pos_iff.mp hn)]

theorem actual_generic_plane_zero_outside {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hlu:l≤u) (m:ℕ) (z:ℂ) (hz:z∉actualAnnulus l u):actualGenericPlaneZero A m z=0:=by
  unfold actualGenericPlaneZero
  rw [actual_generic_radial_zero_outside A hlu ‖z‖ hz,Complex.ofReal_zero,zero_mul]

theorem actual_generic_plane_zero_compact {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hlu:l≤u) (m:ℕ):HasCompactSupport (actualGenericPlaneZero A m):=by
  have hs:Function.support (actualGenericPlaneZero A m)⊆Metric.closedBall 0 u:=by
    intro z hz
    by_contra hn
    have hR:¬‖z‖≤u:=by simpa using hn
    exact hz (actual_generic_plane_zero_outside A hlu m z (fun h=>hR (show ‖z‖<u from h.2).le))
  exact (isCompact_closedBall (0:ℂ) u).of_isClosed_subset isClosed_closure
    (closure_minimal hs (isCompact_closedBall (0:ℂ) u).isClosed)

theorem actual_generic_annulus_open (l u:ℝ):IsOpen (actualAnnulus l u):=
  isOpen_Ioo.preimage continuous_norm

theorem actual_generic_plane_zero_ae_differentiable {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (hlu:l≤u) (m:ℕ):
    ∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ (actualGenericPlaneZero A m) z:=by
  filter_upwards [actual_plane_norm_seam_null l,actual_plane_norm_seam_null seam,actual_plane_norm_seam_null u]
    with z ha hs hb
  by_cases hz:z∈actualAnnulus l u
  · have hr:‖z‖∈Ioo l u:=hz
    have hd:DifferentiableAt ℝ (actualGenericPlaneMode A m) z:=
      actual_plane_mode_differentiable m _ z (norm_pos_iff.mp (hl.trans hr.1))
        ((A.derivative ‖z‖ hr hs).ofReal_comp).differentiableAt
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [(actual_generic_annulus_open l u).mem_nhds hz] with w hw
      exact actual_generic_plane_zero_inside A hl m w hw)
  · have hn:¬‖z‖∈Ioo l u:=hz
    simp only [mem_Ioo,not_and_or,not_lt] at hn
    rcases hn with ha'|hb'
    · have hlt:‖z‖<l:=lt_of_le_of_ne ha' ha
      exact (differentiableAt_const (𝕜:=ℝ) (c:=(0:ℂ))).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
        exact actual_generic_plane_zero_outside A hlu m w (fun h=>(not_lt_of_ge hw.le) h.1))
    · have hlt:u<‖z‖:=lt_of_le_of_ne hb' hb.symm
      exact (differentiableAt_const (𝕜:=ℝ) (c:=(0:ℂ))).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with w hw
        exact actual_generic_plane_zero_outside A hlu m w (fun h=>(not_lt_of_ge hw.le) h.2))

theorem actual_generic_plane_zero_weak_H1 {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (hlu:l≤u) (m:ℕ):ActualZeroExtensionWeakH1 (actualAnnulus l u) (actualGenericPlaneZero A m):=by
  obtain ⟨K,hK⟩:=actual_generic_plane_zero_lipschitz A hl hlu m
  have hc:=actual_generic_plane_zero_compact A hlu m
  have hd:=actual_generic_plane_zero_ae_differentiable A hl hlu m
  exact ⟨actual_generic_plane_zero_outside A hlu m,hK.continuous.memLp_of_hasCompactSupport hc,
    actual_lipschitz_compact_fderiv_memLp _ K hK hc,actual_lipschitz_compact_projection_weak_IBP _ K hK hc hd⟩

#print axioms BaurAnnulus.actual_general_radial_closed_lipschitz
#print axioms BaurAnnulus.actual_generic_radial_clamp_mem
#print axioms BaurAnnulus.actual_generic_radial_zero_lipschitz
#print axioms BaurAnnulus.actual_generic_radial_zero_bounded
#print axioms BaurAnnulus.actual_generic_radial_zero_inside
#print axioms BaurAnnulus.actual_generic_radial_zero_outside
#print axioms BaurAnnulus.actual_generic_plane_zero_lipschitz
#print axioms BaurAnnulus.actual_generic_plane_zero_inside
#print axioms BaurAnnulus.actual_generic_plane_zero_outside
#print axioms BaurAnnulus.actual_generic_plane_zero_compact
#print axioms BaurAnnulus.actual_generic_annulus_open
#print axioms BaurAnnulus.actual_generic_plane_zero_ae_differentiable
#print axioms BaurAnnulus.actual_generic_plane_zero_weak_H1
end BaurAnnulus
