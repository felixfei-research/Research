import IRWRadius
import Mathlib.Tactic
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace IRWHarmonic

def positiveSector : Set State := {z | 0<z.1 ∧ 0<z.2}

theorem positive_sector_measurable : MeasurableSet positiveSector :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)

def reachable (μ : Measure ℝ) [IsFiniteMeasure μ] (z : State) : Prop :=
  ∃ n,0<killedStep μ n z positiveSector

theorem positive_increment_interval (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hcenter : (∫ x,x ∂μ)=0) (hvariance : (∫ x,x^2 ∂μ)=1)
    (hi : Integrable (fun x : ℝ=>x) μ) :
    ∃ b B : ℝ,0<b ∧ b≤B ∧ 0<μ (Icc b B) := by
  have pos : 0<μ (Ioi 0) := by
    by_contra! hm
    have hnonpos : ∀ᵐ x ∂μ, x≤0 := ae_iff.mpr (by simpa only [not_le] using le_antisymm hm bot_le)
    have hn : 0≤ᵐ[μ] fun x=>-x := hnonpos.mono fun _ h=>neg_nonneg.mpr h
    have hnz : ∀ᵐ x ∂μ, -x=0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).mp
      simpa [hcenter] using (integral_neg (μ:=μ) (fun x : ℝ=>x))
    have he := integral_congr_ae (hnz.mono (fun x hx=>show x^2=0 by rw [neg_eq_zero.mp hx]; norm_num))
    simpa [hvariance] using he
  let s : ℕ→Set ℝ := fun n=>Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)
  have hUnion : (⋃ n,s n)=Ioi 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (show 0<(1:ℝ)/((n:ℝ)+1) by positivity).trans_le hn.1
    · intro hx
      have hx0 : 0<x := hx
      obtain ⟨n,hn⟩ := exists_nat_gt (max x x⁻¹)
      have hn' : max x x⁻¹ < (n:ℝ)+1 := by linarith
      have hn1 : x≤(n:ℝ)+1 := (le_max_left _ _).trans hn'.le
      have hn2 : x⁻¹≤(n:ℝ)+1 := (le_max_right _ _).trans hn'.le
      refine mem_iUnion.2 ⟨n,?_⟩
      exact ⟨(div_le_iff₀ (by positivity)).2 (by
        have H := mul_le_mul_of_nonneg_left hn2 hx0.le
        rw [mul_inv_cancel₀ hx0.ne'] at H
        exact H),hn1⟩
  obtain ⟨n,hn⟩ : ∃ n,0<μ (s n) := by
    by_contra! h
    have H : μ (⋃ n,s n)=0 := measure_iUnion_null fun n=>le_antisymm (h n) bot_le
    rw [hUnion] at H
    exact pos.ne' H
  exact ⟨_,_,by positivity,by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α:=ℝ) n],hn⟩

noncomputable def window (z : State) (b B : ℝ) (n : ℕ) : Set State :=
  {q | z.1≤q.1 ∧ q.1≤z.1+(n:ℝ)*(z.2+B*n) ∧
    z.2+b*n≤q.2 ∧ q.2≤z.2+B*n}

theorem window_measurable (z : State) (b B : ℝ) (n : ℕ) :
    MeasurableSet (window z b B n) := by
  unfold window
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le measurable_const measurable_snd).inter
     (measurableSet_le measurable_snd measurable_const)))

theorem window_positive {z : State} (hz : z∈positiveSector) {b B : ℝ} (hb : 0<b)
    (n : ℕ) {q : State} (hq : q∈window z b B n) : q∈positiveSector := by
  rcases hq with ⟨haa,_,hvv,_⟩
  exact ⟨hz.1.trans_le haa,(show 0<z.2+b*n by have := hz.2; positivity).trans_le hvv⟩

theorem window_step {z q : State} {b B x : ℝ} (hb : 0<b) (hB : b≤B)
    (hz : z∈positiveSector) {n : ℕ} (hq : q∈window z b B n) (hx : x∈Icc b B) :
    flight q x∈window z b B (n+1) := by
  have hb0 : 0≤B := hb.le.trans hB
  have hn : 0≤(n:ℝ) := by positivity
  have hs := window_positive hz hb n hq
  rcases hq with ⟨haa,ha,hvv,hv⟩
  change z.1≤q.1+q.2+x ∧ q.1+q.2+x≤z.1+((n+1:ℕ):ℝ)*(z.2+B*((n+1:ℕ):ℝ)) ∧
    z.2+b*((n+1:ℕ):ℝ)≤q.2+x ∧ q.2+x≤z.2+B*((n+1:ℕ):ℝ)
  push_cast
  exact ⟨by linarith [hs.2,hx.1],by nlinarith [mul_nonneg hb0 hn,hx.2],
    by linarith [hx.1],by linarith [hx.2]⟩

theorem positive_window_mass (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : State} (hz : z∈positiveSector) {b B : ℝ} (hb : 0<b) (hB : b≤B)
    (hI : 0<μ (Icc b B)) (n : ℕ) :
    0<killedStep μ n z (window z b B n) := by
  induction n with
  | zero =>
    change 0<Kernel.id z (window z b B 0)
    rw [Kernel.id,Kernel.deterministic_apply,Measure.dirac_apply' _ (window_measurable _ _ _ _)]
    have H : z∈window z b B 0 := by simp [window]
    simp [H]
  | succ n ih =>
    rw [killed_step_other_side,Kernel.comp_apply' _ _ _ (window_measurable _ _ _ _)]
    have hDom (q : State) : (window z b B n).indicator (fun _=>μ (Icc b B)) q ≤
        killed μ q (window z b B (n+1)) := by
      by_cases hq : q∈window z b B n
      · have hp := window_positive hz hb n hq
        rw [Set.indicator_of_mem hq,killed_apply_exact μ q (Or.inl hp.1) (window_measurable _ _ _ _)]
        exact measure_mono (fun x hx=>⟨window_step hb hB hz hq hx,
          (window_positive hz hb (n+1) (window_step hb hB hz hq hx)).1⟩)
      · simp [Set.indicator_of_notMem hq]
    have h := lintegral_mono (μ:=killedStep μ n z) hDom
    rw [lintegral_indicator_const (window_measurable _ _ _ _)] at h
    exact (ENNReal.mul_pos hI.ne' ih.ne').trans_le h

theorem origin_reachable (μ : Measure ℝ) [IsFiniteMeasure μ] {b B : ℝ}
    (hb : 0<b) (hI : 0<μ (Icc b B)) : reachable μ (0,0) := by
  refine ⟨1,?_⟩
  have h0 : (0,0)∈admissible := Or.inr rfl
  have hStep : killedStep μ 1=killed μ := by simp [killedStep]
  rw [hStep,killed_apply_exact μ _ h0 positive_sector_measurable]
  exact hI.trans_le (measure_mono (fun x hx=>by
    have hx' := hb.trans_le hx.1
    simp [flight,positiveSector,hx']))

end IRWHarmonic
