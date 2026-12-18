import SemidiskApproximation

noncomputable section
namespace SemidiskModel
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

theorem mode_gradient_bounded {k : ℝ} (hk : 0<k) {p : Point} (hr : 0<radius p) :
    |modeX k p.1 p.2| ≤ k ∧ |modeY k p.1 p.2| ≤ 3*k/2 := by
  let r := radius p
  have hrr : 0<r := hr
  have h := coordinate_abs_le_radius p
  have hx : |p.1/r|≤1 := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact h.1
  have hy : |p.2/r|≤1 := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact h.2
  have V : |profile k r| ≤ k/2 := by
    simpa only [abs_of_pos hrr, profile] using raw_peak_flat_le hk r hr.ne'
  have L : profileD k r*r = k*j1p (k*r) - profile k r := by
    unfold profileD profile
    field_simp [hrr.ne']
    <;> ring
  have Z : |profileD k r*r| ≤ k := by
    rw [L]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hk]
    have T := mul_le_mul_of_nonneg_left (j1p_abs_le_half (k*r)) hk.le
    linarith
  constructor
  · have E : modeX k p.1 p.2 = (p.1/r)*(p.2/r)*(profileD k r*r) := by
      obtain ⟨x,y⟩ := p
      unfold modeX rPartialX
      change y*profileD k r*(x/r) = _
      field_simp [hrr.ne']
      <;> ring
    rw [E,abs_mul,abs_mul]
    have U : |p.1/r| * |p.2/r| ≤ 1 := by
      exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul U Z (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have E : modeY k p.1 p.2 = profile k r + (p.2/r)^2*(profileD k r*r) := by
      obtain ⟨x,y⟩ := p
      unfold modeY rPartialY
      change profile k r + y*profileD k r*(y/r) = _
      field_simp [hrr.ne']
      <;> ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_pow]
    have T : |p.2/r|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg (p.2/r)) hy 2
    have U := mul_le_mul T Z (abs_nonneg _) (show (0:ℝ)≤1 by norm_num)
    linarith

def cutoffEps (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma cutoffEps_pos (n : ℕ) : 0<cutoffEps n := by unfold cutoffEps; positivity

theorem eventually_cutoff_small {z : ℝ} (hz : 0<z) :
    ∀ᶠ n in atTop, 2*cutoffEps n<z := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/z)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N:ℝ) ≤ n := by exact_mod_cast hn
  have H : 2/z < (n:ℝ)+1 := by linarith
  rw [div_lt_iff₀ hz] at H
  rw [cutoffEps, ← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  linarith

theorem scalarRamp_deriv_identity {t : ℝ} (ht : 2<t) : deriv scalarRamp t=1 := by
  have E : scalarRamp =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with w hw
    exact scalarRamp_identity hw.le
  rw [E.deriv_eq,deriv_id]

theorem approximant_eventually_exact {k j : ℝ} (hk : 0<k) (hz : j1 j=0)
    (hFirst : ∀ r ∈ Ioo 0 j, 0<j1 r) {p : Point} (hp : p∈domain (j/k)) :
    ∀ᶠ n in atTop, approximant k j (cutoffEps n) p=mode k p ∧
      dx (approximant k j (cutoffEps n)) p = modeX k p.1 p.2 ∧
      dy (approximant k j (cutoffEps n)) p = modeY k p.1 p.2 := by
  filter_upwards [eventually_cutoff_small (mode_positive_of_firstRoot hk hFirst p hp)] with n hn
  have he := cutoffEps_pos n
  have T : 2 < mode k p/cutoffEps n := (lt_div_iff₀ he).mpr hn
  refine ⟨?_,?_⟩
  · rw [approximant,if_pos hp,scalarRamp_identity T.le,← mul_div_assoc,mul_div_cancel_left₀ _ he.ne']
  · simpa only [scalarRamp_deriv_identity T,one_mul] using approximant_derivative hk hz he hp

theorem domain_measure_ne_top (R : ℝ) : volume (domain R) ≠ ⊤ := by
  have E := (closure_domain_compact_subset R).trans (Subset.rfl :
    Icc (-R) R ×ˢ Icc 0 R ⊆ Icc (-R) R ×ˢ Icc 0 R)
  exact ne_top_of_le_ne_top ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
    (measure_mono (subset_closure.trans E))

/-- Exact stabilization at each interior point suffices for DCT; the uniformly bounded
energies live on the actual bounded (2)-dimensional semidisk. -/
theorem small_support_DCT {R B : ℝ} {F : ℕ → Point → ℝ} {G : Point → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (domain R)))
    (hB : ∀ n p, p∈domain R → |F n p| ≤ B)
    (hEq : ∀ p∈domain R, ∀ᶠ n in atTop, F n p=G p) :
    Tendsto (fun n => ∫ p in domain R, F n p) atTop (𝓝 (∫ p in domain R, G p)) := by
  haveI : IsFiniteMeasure (volume.restrict (domain R)) :=
    isFiniteMeasure_restrict.mpr (domain_measure_ne_top R)
  apply tendsto_integral_of_dominated_convergence (fun _ => B) hF (integrable_const B)
  · intro n
    filter_upwards [ae_restrict_mem (domain_measurable R)] with p hp
    exact hB n p hp
  · filter_upwards [ae_restrict_mem (domain_measurable R)] with p hp
    have E : (fun n => F n p) =ᶠ[atTop] (fun _ => G p) := hEq p hp
    exact tendsto_const_nhds.congr' E.symm

#print axioms approximant_eventually_exact

def modeEnergy (k : ℝ) (p : Point) := (modeX k p.1 p.2)^2 + (modeY k p.1 p.2)^2

theorem all_mode_approximation_limits {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ r ∈ Ioo 0 j, 0<j1 r) :
    let Ω := domain (j/k)
    let f := fun n => approximant k j (cutoffEps n)
    (Tendsto (fun n => ∫ p in Ω, (f n p)^2) atTop (𝓝 (∫ p in Ω, (mode k p)^2))) ∧
    (Tendsto (fun n => ∫ p in Ω, testEnergy (f n) p) atTop (𝓝 (∫ p in Ω, modeEnergy k p))) ∧
    ((∫ p in Ω, modeEnergy k p) = k^2*(∫ p in Ω, (mode k p)^2)) ∧
    Tendsto (fun n => ∫ p in Ω, (f n p - mode k p)^2 +
      (dx (f n) p - modeX k p.1 p.2)^2 + (dy (f n) p - modeY k p.1 p.2)^2) atTop (𝓝 0) := by
  let Ω := domain (j/k)
  let f := fun n => approximant k j (cutoffEps n)
  obtain ⟨K,K1,KR⟩ := scalarRamp_deriv_bound
  have K0 : 0≤K := zero_le_one.trans K1
  let C := 1 + j/2 + K*(3*k/2)
  have C0 : 0≤C := by dsimp [C]; positivity
  have F (n : ℕ) : ContDiff ℝ 1 (f n) :=
    (approximant_smooth hk hz (cutoffEps_pos n)).of_le (by norm_num)
  have SU (n : ℕ) := approximant_support hk hz (cutoffEps_pos n)
  have VS : ∀ p∈Ω, |mode k p| ≤ C := by
    intro p hp
    have E := mode_abs_y_bound hk p
    have Y := (coordinate_abs_le_radius p).2.trans hp.2.le
    have R := mul_le_mul_of_nonneg_left Y (show 0≤k/2 by positivity)
    have Y' : (k/2)*(j/k)=j/2 := by field_simp
    rw [Y'] at R
    have Q := mul_nonneg K0 (show 0≤3*k/2 by positivity)
    dsimp [C]
    linarith
  have FS (n : ℕ) (p : Point) (hp : p∈Ω) : |f n p|≤C :=
    (approximant_abs_le (cutoffEps_pos n) hp).trans (VS p hp)
  have VG (p : Point) (hp : p∈Ω) :
      |modeX k p.1 p.2|≤ 3*k/2 ∧ |modeY k p.1 p.2|≤3*k/2 := by
    have E := mode_gradient_bounded hk (radius_pos_of_y_pos hp.1)
    exact ⟨E.1.trans (by linarith),E.2⟩
  have FG (n : ℕ) (p : Point) (hp : p∈Ω) : |dx (f n) p|≤C ∧ |dy (f n) p|≤C := by
    have L := approximant_derivative hk hz (cutoffEps_pos n) hp
    have P := VG p hp
    have A (v : ℝ) (hv : |v|≤3*k/2) :
        |deriv scalarRamp (mode k p/cutoffEps n)*v|≤C := by
      rw [abs_mul]
      have E := mul_le_mul (KR (mode k p/cutoffEps n)) hv (abs_nonneg v) K0
      dsimp [C]
      linarith
    exact ⟨by rw [L.1]; exact A _ P.1,by rw [L.2]; exact A _ P.2⟩
  have VG' (p : Point) (hp : p∈Ω) : |modeX k p.1 p.2|≤C ∧ |modeY k p.1 p.2|≤C := by
    have E := VG p hp
    have Q := mul_le_mul_of_nonneg_right K1 (show 0≤3*k/2 by positivity)
    dsimp [C]
    constructor <;> linarith [E.1,E.2]
  have sqB {x : ℝ} (H : |x|≤C) : |x^2|≤C^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) H 2
  have mulB {x y : ℝ} (X : |x|≤C) (Y : |y|≤C) : |x*y|≤C^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul X Y (abs_nonneg _) C0
  have M : Tendsto (fun n => ∫ p in Ω, (f n p)^2) atTop (𝓝 (∫ p in Ω, (mode k p)^2)) := by
    apply small_support_DCT (B:=C^2) (fun n => ((F n).continuous.pow 2).aestronglyMeasurable)
      (fun n p hp => sqB (FS n p hp))
    intro p hp
    filter_upwards [approximant_eventually_exact hk hz hFirst hp] with n hn
    dsimp only [f]
    rw [hn.1]
  have E : Tendsto (fun n => ∫ p in Ω, testEnergy (f n) p) atTop (𝓝 (∫ p in Ω, modeEnergy k p)) := by
    apply small_support_DCT (B:=C^2+C^2)
      (fun n => (((dx_cont (F n)).pow 2).add ((dy_cont (F n)).pow 2)).aestronglyMeasurable)
    · intro n p hp
      exact (abs_add_le _ _).trans (add_le_add (sqB (FG n p hp).1) (sqB (FG n p hp).2))
    · intro p hp
      filter_upwards [approximant_eventually_exact hk hz hFirst hp] with n hn
      simp only [testEnergy,modeEnergy,f,hn.2.1,hn.2.2]
  have MX : ContinuousOn (fun p => modeX k p.1 p.2) Ω := (modeX_smoothOn k _).continuousOn
  have MY : ContinuousOn (fun p => modeY k p.1 p.2) Ω := (modeY_smoothOn k _).continuousOn
  have U : Tendsto (fun n => ∫ p in Ω, dx (f n) p*modeX k p.1 p.2 + dy (f n) p*modeY k p.1 p.2)
      atTop (𝓝 (∫ p in Ω, modeEnergy k p)) := by
    apply small_support_DCT (B:=C^2+C^2)
    · intro n
      exact ((((dx_cont (F n)).continuousOn.mul MX).add
        ((dy_cont (F n)).continuousOn.mul MY)).aestronglyMeasurable (domain_measurable _))
    · intro n p hp
      exact (abs_add_le _ _).trans (add_le_add (mulB (FG n p hp).1 (VG' p hp).1)
        (mulB (FG n p hp).2 (VG' p hp).2))
    · intro p hp
      filter_upwards [approximant_eventually_exact hk hz hFirst hp] with n hn
      rw [hn.2.1,hn.2.2]
      simp only [modeEnergy,pow_two]
  have V : Tendsto (fun n => ∫ p in Ω, f n p*mode k p) atTop (𝓝 (∫ p in Ω, (mode k p)^2)) := by
    apply small_support_DCT (B:=C^2)
      (fun n => ((F n).continuous.mul (mode_continuous hk)).aestronglyMeasurable)
      (fun n p hp => mulB (FS n p hp) (VS p hp))
    intro p hp
    filter_upwards [approximant_eventually_exact hk hz hFirst hp] with n hn
    dsimp only [f]
    rw [hn.1,pow_two]
  have W (n : ℕ) : (∫ p in Ω, dx (f n) p*modeX k p.1 p.2 + dy (f n) p*modeY k p.1 p.2) =
      k^2*(∫ p in Ω, f n p*mode k p) := by
    rw [weak_mode hk (F n) (SU n).1 (SU n).2,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    ring
  have D : Tendsto (fun n => k^2*(∫ p in Ω, f n p*mode k p)) atTop
      (𝓝 (k^2*(∫ p in Ω, (mode k p)^2))) := V.const_mul _
  refine ⟨M,E,tendsto_nhds_unique U (D.congr' (Eventually.of_forall fun n => (W n).symm)),?_⟩
  have SQ {x y : ℝ} (hx : |x|≤C) (hy : |y|≤C) : |(x-y)^2|≤(C+C)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hx hy)) 2
  have Z : Tendsto (fun n => ∫ p in Ω, (f n p - mode k p)^2 +
      (dx (f n) p - modeX k p.1 p.2)^2 + (dy (f n) p - modeY k p.1 p.2)^2)
      atTop (𝓝 (∫ _ in Ω, (0:ℝ))) := by
    apply small_support_DCT (B:=(C+C)^2 + (C+C)^2 + (C+C)^2)
    · intro n
      exact (((((F n).continuous.sub (mode_continuous hk)).pow 2).continuousOn.add
        ((((dx_cont (F n)).continuousOn.sub MX).pow 2))).add
        ((((dy_cont (F n)).continuousOn.sub MY).pow 2))).aestronglyMeasurable (domain_measurable _)
    · intro n p hp
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (SQ (FS n p hp) (VS p hp)) (SQ (FG n p hp).1 (VG' p hp).1)))
        (SQ (FG n p hp).2 (VG' p hp).2))
    · intro p hp
      filter_upwards [approximant_eventually_exact hk hz hFirst hp] with n hn
      simp only [f,hn.1,hn.2.1,hn.2.2,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  simpa only [integral_zero] using Z

#print axioms all_mode_approximation_limits
