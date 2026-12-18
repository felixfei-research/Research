import ZwartScaleShift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ZwartRough

noncomputable def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem dyadic_pos (n : ℕ) : 0<dyadic n := by unfold dyadic; positivity

theorem dyadic_zero : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def rightPointHolder (f : ℝ→ℝ) (x β : ℝ) : Prop :=
  ∃ C≥0, ∃ η>0, ∀ h∈Ioo 0 η, |f (x+h)-f x|≤C*h^β

theorem no_holder_from_dyadic {f : ℝ→ℝ} {x s β a : ℝ}
    (hsβ : s/2<β) (ha : 0<a)
    (h : ∀ N : ℕ, ∃ n≥N, a*(dyadic n)^(s/2)< |f (x+dyadic n)-f x|) :
    ¬rightPointHolder f x β := by
  rintro ⟨C,hC,η,hη,hH⟩
  have hT : Tendsto (fun n => (dyadic n)^(β-s/2)) atTop (𝓝 0) := by
    have hh : ContinuousAt (fun u : ℝ=>u^(β-s/2)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have hz : (0:ℝ)^(β-s/2)=0 := Real.zero_rpow (by linarith)
    simpa only [Function.comp_def,hz] using hh.tendsto.comp dyadic_zero
  have hU : Tendsto (fun n => C*(dyadic n)^(β-s/2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hT
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((dyadic_zero.eventually_lt_const hη).and (hU.eventually_lt_const ha))
  obtain ⟨n,hn,hBad⟩ := h N
  obtain ⟨hη',hSmall⟩ := hN n hn
  have hScale : (dyadic n)^β=(dyadic n)^(β-s/2)*(dyadic n)^(s/2) := by
    rw [←Real.rpow_add (dyadic_pos n)]; congr 1; ring
  have hUpper := hH (dyadic n) ⟨dyadic_pos n,hη'⟩
  rw [hScale,←mul_assoc] at hUpper
  exact (not_lt_of_ge (hUpper.trans (mul_lt_mul_of_pos_right hSmall (Real.rpow_pos_of_pos (dyadic_pos n) _)).le)) hBad

theorem often_event_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ→Set Ω) (hm : ∀ n,MeasurableSet (E n)) {c : ℝ≥0∞}
    (hl : ∀ᶠ n in atTop,c≤μ (E n)) :
    c≤μ {ω | ∀ N : ℕ, ∃ n≥N,ω∈E n} := by
  let T := fun N : ℕ => ⋃ n : ℕ, ⋃ _ : n≥N, E n
  have hT (N) : MeasurableSet (T N) := MeasurableSet.iUnion
    (fun n => MeasurableSet.iUnion (fun _ : n≥N => hm n))
  have hTA : Antitone T := by
    intro N M hNM x hx
    simp only [T,mem_iUnion] at hx ⊢
    obtain ⟨n,hn,he⟩ := hx
    exact ⟨n,hNM.trans hn,he⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  have hlower (M) : c≤μ (T M) := by
    apply (hN (max M N) (le_max_right _ _)).trans
    apply measure_mono
    intro ω hω
    simp only [T,mem_iUnion]
    exact ⟨max M N,le_max_left _ _,hω⟩
  have hTend := tendsto_measure_iInter_atTop (μ:=μ) (fun n => (hT n).nullMeasurableSet)
    hTA ⟨0,measure_ne_top μ _⟩
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hTend (Eventually.of_forall hlower)
  convert hh using 2
  ext ω
  simp [T]

end ZwartRough
