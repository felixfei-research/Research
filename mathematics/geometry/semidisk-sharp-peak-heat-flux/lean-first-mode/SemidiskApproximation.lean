import SemidiskWeak
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace SemidiskModel
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

def scalarRamp (t : ℝ) := t*Real.smoothTransition (t-1)

theorem scalarRamp_smooth : ContDiff ℝ ∞ scalarRamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem scalarRamp_zero {t : ℝ} (h : t≤1) : scalarRamp t=0 := by
  unfold scalarRamp
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

theorem scalarRamp_identity {t : ℝ} (h : 2≤t) : scalarRamp t=t := by
  unfold scalarRamp
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem scalarRamp_abs_le (t : ℝ) : |scalarRamp t| ≤ |t| := by
  unfold scalarRamp
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem scalarRamp_deriv_bound :
    ∃ K : ℝ, 1≤K ∧ ∀ t, |deriv scalarRamp t| ≤ K := by
  have C := (contDiff_infty_iff_deriv.mp scalarRamp_smooth).2.continuous
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:= (1:ℝ)) (b:=2)).image C.abs).bddAbove
  refine ⟨max 1 B,le_max_left _ _,fun t => ?_⟩
  by_cases H : t ∈ Icc (1:ℝ) 2
  · exact (hB ⟨t,H,rfl⟩).trans (le_max_right _ _)
  · by_cases T : t < 1
    · have E : scalarRamp =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds T] with s hs
        exact scalarRamp_zero (le_of_lt hs)
      rw [E.deriv_eq,deriv_const,abs_zero]
      exact (zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _)
    · have T' : 2<t := lt_of_not_ge (fun N => H ⟨le_of_not_gt T,N⟩)
      have E : scalarRamp =ᶠ[𝓝 t] id := by
        filter_upwards [Ioi_mem_nhds T'] with s hs
        exact scalarRamp_identity (le_of_lt hs)
      rw [E.deriv_eq,deriv_id,abs_one]
      exact le_max_left _ _

def approximant (k j ε : ℝ) (p : Point) : ℝ := by
  classical
  exact if p ∈ domain (j/k) then ε*scalarRamp (mode k p/ε) else 0

theorem mode_abs_y_bound {k : ℝ} (hk : 0<k) (p : Point) :
    |mode k p| ≤ (k/2)*|p.2| := by
  unfold mode
  split
  · simp
    positivity
  · rename_i h
    have hR : 0 < radius p := lt_of_le_of_ne (radius_nonneg _) (Ne.symm h)
    rw [abs_div,abs_mul,abs_of_pos hR,div_le_iff₀ hR]
    have V := j1_abs_le_half_mul (mul_nonneg hk.le hR.le)
    have L := mul_le_mul_of_nonneg_right V (abs_nonneg p.2)
    exact L.trans_eq (by ring)

theorem mode_continuous {k : ℝ} (hk : 0<k) : Continuous (mode k) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases H : radius p=0
  · have V : p.1^2+p.2^2=0 := by
      apply (Real.sqrt_eq_zero (by positivity)).mp
      exact H
    have hy : p.2=0 := by
      have P : p.2^2=0 := by nlinarith [sq_nonneg p.1]
      exact pow_eq_zero P
    have H0 : mode k p=0 := by simp [mode,H]
    have U : Tendsto (fun q : Point => (k/2)*|q.2|) (𝓝 p) (𝓝 0) := by
      have C : Continuous (fun q : Point => (k/2)*|q.2|) := continuous_const.mul continuous_snd.abs
      have K := C.continuousAt (x:=p)
      change Tendsto (fun q : Point => (k/2)*|q.2|) (𝓝 p) (𝓝 ((k/2)*|p.2|)) at K
      simpa only [hy,abs_zero,mul_zero] using K
    rw [ContinuousAt,H0]
    exact squeeze_zero_norm (fun q => mode_abs_y_bound hk q) U
  · exact (mode_contDiffAt_of_radius_pos k (lt_of_le_of_ne (radius_nonneg _) (Ne.symm H))).continuousAt

theorem approximant_smooth {k j ε : ℝ} (hk : 0<k) (hz : j1 j=0) (he : 0<ε) :
    ContDiff ℝ ∞ (approximant k j ε) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases H : p ∈ domain (j/k)
  · have hR := radius_pos_of_y_pos H.1
    have C : ContDiffAt ℝ ∞ (fun q => ε*scalarRamp (mode k q/ε)) p := contDiffAt_const.mul (scalarRamp_smooth.contDiffAt.comp p
      ((mode_contDiffAt_of_radius_pos k hR).div_const ε))
    apply C.congr_of_eventuallyEq
    filter_upwards [(isOpen_domain _).mem_nhds H] with q hq
    exact if_pos hq
  · by_cases Hc : p ∈ closure (domain (j/k))
    · have E : mode k p = 0 := by
        have CY : IsClosed {q : Point | 0≤q.2} := isClosed_le continuous_const continuous_snd
        have hRC : Continuous radius := by unfold radius; fun_prop
        have CR : IsClosed {q : Point | radius q≤j/k} := isClosed_le hRC continuous_const
        have Y : 0≤p.2 := closure_minimal (fun q hq => hq.1.le) CY Hc
        have R : radius p≤j/k := closure_minimal (fun q hq => hq.2.le) CR Hc
        by_cases Q : p.2=0
        · obtain ⟨x,y⟩ := p
          change y=0 at Q
          subst y
          exact mode_boundary_flat _ _
        · have hR : radius p=j/k := le_antisymm R (le_of_not_gt fun q => H ⟨lt_of_le_of_ne Y (Ne.symm Q),q⟩)
          exact mode_boundary_arc hk hz hR
      have O : ∀ᶠ q in 𝓝 p, mode k q<ε :=
        ((isOpen_lt (mode_continuous hk) continuous_const).mem_nhds (show mode k p<ε from E ▸ he))
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [O] with q hq
      unfold approximant
      split
      · rw [scalarRamp_zero (by rw [div_le_iff₀ he,one_mul]; exact hq.le),mul_zero]
      · rfl
    · apply contDiffAt_const.congr_of_eventuallyEq
      have E := (isClosed_closure (s:=domain (j/k))).isOpen_compl.mem_nhds Hc
      filter_upwards [E] with q hq
      unfold approximant
      exact if_neg fun Q => hq (subset_closure Q)

#print axioms approximant_smooth

theorem coordinate_abs_le_radius (p : Point) :
    |p.1| ≤ radius p ∧ |p.2| ≤ radius p := by
  unfold radius
  constructor
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg p.2])
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg p.1])

theorem closure_domain_compact_subset (R : ℝ) :
    closure (domain R) ⊆ Icc (-R) R ×ˢ Icc (0:ℝ) R := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro p hp
  have H := coordinate_abs_le_radius p
  have xr := (abs_le.mp (H.1.trans hp.2.le))
  have yr := (abs_le.mp (H.2.trans hp.2.le))
  exact ⟨xr,⟨hp.1.le,yr.2⟩⟩

theorem mode_zero_closure_boundary {k j : ℝ} (hk : 0<k) (hz : j1 j=0) {p : Point}
    (hp : p ∈ closure (domain (j/k))) (hn : p ∉ domain (j/k)) :
    mode k p = 0 := by
  have CY : IsClosed {q : Point | 0≤q.2} := isClosed_le continuous_const continuous_snd
  have hRC : Continuous radius := by unfold radius; fun_prop
  have CR : IsClosed {q : Point | radius q≤j/k} := isClosed_le hRC continuous_const
  have Y : 0≤p.2 := closure_minimal (fun q hq => hq.1.le) CY hp
  have R : radius p≤j/k := closure_minimal (fun q hq => hq.2.le) CR hp
  by_cases Q : p.2=0
  · obtain ⟨x,y⟩ := p
    change y=0 at Q
    subst y
    exact mode_boundary_flat _ _
  · exact mode_boundary_arc hk hz (le_antisymm R (le_of_not_gt fun q => hn ⟨lt_of_le_of_ne Y (Ne.symm Q),q⟩))

theorem approximant_support {k j ε : ℝ} (hk : 0<k) (hz : j1 j=0) (he : 0<ε) :
    HasCompactSupport (approximant k j ε) ∧ tsupport (approximant k j ε) ⊆ domain (j/k) := by
  have H : tsupport (approximant k j ε) ⊆ closure (domain (j/k)) ∩ {p | ε≤mode k p} := by
    apply closure_minimal _ (isClosed_closure.inter (isClosed_le continuous_const (mode_continuous hk)))
    intro p hp
    by_cases Q : p ∈ domain (j/k)
    · refine ⟨subset_closure Q,?_⟩
      by_contra K
      have AA : mode k p/ε ≤ 1 := (div_le_iff₀ he).mpr (by simpa using (le_of_lt (lt_of_not_ge K)))
      exact hp (by simp [approximant,Q,scalarRamp_zero AA])
    · exact (hp (by unfold approximant; rw [if_neg Q])).elim
  refine ⟨(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (H.trans (inter_subset_left.trans (closure_domain_compact_subset _))),?_⟩
  intro p hp
  by_contra hO
  have hH := H hp
  have U : ε≤mode k p := hH.2
  rw [mode_zero_closure_boundary hk hz hH.1 hO] at U
  exact (not_le_of_gt he) U

theorem approximant_abs_le {k j ε : ℝ} (he : 0<ε) {p : Point}
    (hp : p ∈ domain (j/k)) :
    |approximant k j ε p| ≤ |mode k p| := by
  rw [approximant,if_pos hp,abs_mul,abs_of_pos he]
  have L := mul_le_mul_of_nonneg_left (scalarRamp_abs_le (mode k p/ε)) he.le
  rw [abs_div,abs_of_pos he,← mul_div_assoc,mul_div_cancel_left₀ _ he.ne'] at L
  exact L

theorem approximant_derivative {k j ε : ℝ} (hk : 0<k) (hz : j1 j=0) (he : 0<ε)
    {p : Point} (hp : p ∈ domain (j/k)) :
    dx (approximant k j ε) p = deriv scalarRamp (mode k p/ε) * modeX k p.1 p.2 ∧
    dy (approximant k j ε) p = deriv scalarRamp (mode k p/ε) * modeY k p.1 p.2 := by
  obtain ⟨x,y⟩ := p
  let p : Point := (x,y)
  have hR := radius_pos_of_y_pos hp.1
  have S := approximant_smooth hk hz he
  have fr : ∀ t : ℝ, HasDerivAt scalarRamp (deriv scalarRamp t) t :=
    fun t => (scalarRamp_smooth.differentiable (by simp) t).hasDerivAt
  have X := ((fr (mode k p/ε)).comp x ((mode_hasDerivX k hR).div_const ε)).const_mul ε
  have Y := ((fr (mode k p/ε)).comp y ((mode_hasDerivY k hR).div_const ε)).const_mul ε
  have hx : (fun t => approximant k j ε (t,y)) =ᶠ[𝓝 x] (fun t => ε*scalarRamp (mode k (t,y)/ε)) := by
    have O := ((isOpen_domain (j/k)).preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
    filter_upwards [O] with q hq
    unfold approximant
    exact if_pos hq
  have hy : (fun t => approximant k j ε (x,t)) =ᶠ[𝓝 y] (fun t => ε*scalarRamp (mode k (x,t)/ε)) := by
    have O := ((isOpen_domain (j/k)).preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
    filter_upwards [O] with q hq
    unfold approximant
    exact if_pos hq
  constructor
  · have D := (dx_hasDerivAt (S.differentiable (by simp) p)).unique (X.congr_of_eventuallyEq hx)
    rw [D]
    dsimp only [p]
    field_simp
    <;> ring
  · have D := (dy_hasDerivAt (S.differentiable (by simp) p)).unique (Y.congr_of_eventuallyEq hy)
    rw [D]
    dsimp only [p]
    field_simp
    <;> ring

#print axioms approximant_support
#print axioms approximant_derivative
