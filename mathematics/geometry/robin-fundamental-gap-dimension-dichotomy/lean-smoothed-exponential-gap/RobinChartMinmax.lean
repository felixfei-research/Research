import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

open Filter Topology Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace RobinSmoothing

section Weak

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K]

def WeakConvergence (u : ℕ → H) (v : H) : Prop :=
  ∀ w : H, Tendsto (fun n => ⟪u n,w⟫_ℝ) atTop (𝓝 ⟪v,w⟫_ℝ)

theorem weakConvergence_linear
    (B : ℕ → H →L[ℝ] K) (B₀ : H →L[ℝ] K)
    (u : ℕ → H) (u₀ : H) (C : ℝ)
    (hC : ∀ n, ‖u n‖ ≤ C) (hu : WeakConvergence u u₀)
    (hB : ∀ w, Tendsto (fun n => (B n).adjoint w) atTop (𝓝 (B₀.adjoint w))) :
    WeakConvergence (fun n => B n (u n)) (B₀ u₀) := by
  intro w
  have hsmall : Tendsto (fun n => ⟪u n,(B n).adjoint w-B₀.adjoint w⟫_ℝ)
      atTop (𝓝 0) := by
    have hdist := tendsto_iff_norm_sub_tendsto_zero.mp (hB w)
    have hbound := tendsto_const_nhds.mul hdist (a := C)
    simp only [mul_zero] at hbound
    apply squeeze_zero_norm (fun n => ?_) hbound
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hh := (hu (B₀.adjoint w)).add hsmall
  simp only [inner_sub_right, add_sub_cancel, add_zero, ContinuousLinearMap.adjoint_inner_right] at hh
  exact hh

theorem weak_limit_norm_le (u : ℕ → H) (v : H) {r : ℝ}
    (hu : WeakConvergence u v) (hr : 0≤r) (hcap : ∀ᶠ n in atTop, ‖u n‖ ≤ r) : ‖v‖ ≤ r := by
  have h := le_of_tendsto (hu v) (show ∀ᶠ n in atTop, ⟪u n,v⟫_ℝ ≤ r*‖v‖ from by
    filter_upwards [hcap] with n hn
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  rw [real_inner_self_eq_norm_sq] at h
  by_contra! hf
  nlinarith [mul_pos (show 0<‖v‖-r by linarith) (show 0<‖v‖ by linarith)]

theorem weak_energy_le_of_mass_limit (u : ℕ → H) (v : H) (M : ℕ → ℝ) (m C : ℝ)
    (hu : WeakConvergence u v) (hM : Tendsto M atTop (𝓝 m))
    (hcap : ∀ᶠ n in atTop, ‖u n‖^2 ≤ C * M n) :
    ‖v‖^2 ≤ C*m := by
  have hnon (n : ℕ) : ‖u n‖^2 ≥ 0 := sq_nonneg _
  have hlimit : Tendsto (fun n => C*M n) atTop (𝓝 (C*m)) := tendsto_const_nhds.mul hM
  have hpos : 0≤C*m := le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
    (hcap.mono (fun n h => (hnon n).trans h))
  suffices ‖v‖ ≤ Real.sqrt (C*m) by
    exact (pow_le_pow_left₀ (norm_nonneg _) this _).trans_eq (Real.sq_sqrt hpos)
  by_contra! hf
  let r := (‖v‖+Real.sqrt (C*m))/2
  have hR : Real.sqrt (C*m) < r := by dsimp [r]; linarith
  have hr : 0≤r := (Real.sqrt_nonneg _).trans hR.le
  have hs : C*m < r^2 := by
    rw [← Real.sq_sqrt hpos]
    exact pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) (by decide)
  have hEv : ∀ᶠ n in atTop, ‖u n‖ ≤ r := by
    filter_upwards [hcap, hlimit.eventually_lt_const hs] with n h1 h2
    have h := h1.trans_lt h2
    by_contra! hh
    exact (not_lt_of_ge ((pow_lt_pow_left₀ hh hr (by decide : (2:ℕ) ≠ 0)).le)) h
  have hl := weak_limit_norm_le u v hu hr hEv
  dsimp [r] at hl
  linarith

end Weak

section Frame
variable {V H K ι : Type*}
  [AddCommGroup V] [Module ℝ V] [Fintype ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def trialCombination (U : ι → V) (c : ι → ℝ) : V := ∑ j, c j • U j

def UnitCoefficients (c : ι → ℝ) : Prop := ∑ j, (c j)^2=1

theorem unit_coeff_bound {c : ι → ℝ} (hc : UnitCoefficients c) (j : ι) : |c j|≤1 := by
  classical
  have h : (c j)^2 ≤ ∑ l, (c l)^2 :=
    Finset.single_le_sum (f := fun l => (c l)^2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hc] at h
  by_contra! he
  have := pow_lt_pow_left₀ he zero_le_one (by decide : (2:ℕ)≠0)
  rw [sq_abs] at this
  linarith

structure MinmaxFrame (V H K ι : Type*) [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  mass : V →ₗ[ℝ] H
  energy : V →ₗ[ℝ] K
  value : ℝ
  value_nonneg : 0≤ value
  modes : ι → V
  mode_mass : ∀ c, UnitCoefficients c → ‖mass (trialCombination modes c)‖=1
  mode_energy : ∀ c, UnitCoefficients c → ‖energy (trialCombination modes c)‖^2≤value
  variational : ∀ (U : ι→V) C,
    (∀ c, UnitCoefficients c → 0<‖mass (trialCombination U c)‖ ∧
      ‖energy (trialCombination U c)‖^2 ≤ C*‖mass (trialCombination U c)‖^2) →
      value ≤ C

theorem linear_frame_difference (A B : V →ₗ[ℝ] H)
    (U : ι → V) (C : ℝ) (hC : 0≤C)
    (h : ∀ j, ‖A (U j) - B (U j)‖≤C) (c : ι→ℝ) (hc : UnitCoefficients c) :
    ‖A (trialCombination U c)-B (trialCombination U c)‖ ≤ (Fintype.card ι : ℝ)*C := by
  classical
  simp only [trialCombination, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : ι, C := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (unit_coeff_bound hc j) (h j) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
    _ = _ := by simp

theorem upper_value_of_fixed_trials
    (P : ℕ → MinmaxFrame V H K ι) (P₀ : MinmaxFrame V H K ι)
    (hm : ∀ u, Tendsto (fun n => (P n).mass u) atTop (𝓝 (P₀.mass u)))
    (he : ∀ u, Tendsto (fun n => (P n).energy u) atTop (𝓝 (P₀.energy u)))
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, (P n).value ≤ P₀.value+ε := by
  classical
  let r := Real.sqrt P₀.value
  let C := P₀.value+ε
  have hr : 0≤r := Real.sqrt_nonneg _
  have hC : 0≤C := by dsimp [C]; linarith [P₀.value_nonneg]
  have hr2 : r^2=P₀.value := Real.sq_sqrt P₀.value_nonneg
  let f : ℝ→ℝ := fun d => C*(1-d)^2-(r+d)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : 0<f 0 := by simp [f,hr2,C]; linarith
  have hv : ∀ᶠ d : ℝ in 𝓝[>] 0, 0<f d ∧ d<1 :=
    ((hf.continuousAt.eventually_const_lt hf0).and
      (eventually_lt_nhds (show (0:ℝ)<1 from zero_lt_one))).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,hD⟩ := (hv.and (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] 0, d∈Ioi (0:ℝ))).exists
  have hd0 : 0<d := hD
  let d' := d / ((Fintype.card ι : ℝ)+1)
  have hpos : 0<(Fintype.card ι : ℝ)+1 := by positivity
  have hd' : 0<d' := div_pos hd0 hpos
  have hscale : (Fintype.card ι : ℝ)*d' ≤ d := by
    change _ * (d/((Fintype.card ι : ℝ)+1)) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith
  have hmall : ∀ᶠ n in atTop, ∀ j, ‖(P n).mass (P₀.modes j)-P₀.mass (P₀.modes j)‖≤d' := by
    rw [Filter.eventually_all]
    intro j
    exact ((tendsto_iff_norm_sub_tendsto_zero.mp (hm (P₀.modes j))).eventually_lt_const hd').mono
      (fun _ h => h.le)
  have heall : ∀ᶠ n in atTop, ∀ j, ‖(P n).energy (P₀.modes j)-P₀.energy (P₀.modes j)‖≤d' := by
    rw [Filter.eventually_all]
    intro j
    exact ((tendsto_iff_norm_sub_tendsto_zero.mp (he (P₀.modes j))).eventually_lt_const hd').mono
      (fun _ h => h.le)
  filter_upwards [hmall,heall] with n hm' he'
  apply (P n).variational P₀.modes
  intro c hc
  let u := trialCombination P₀.modes c
  have hhM := (linear_frame_difference (P n).mass P₀.mass P₀.modes d' hd'.le hm' c hc).trans hscale
  have hhE := (linear_frame_difference (P n).energy P₀.energy P₀.modes d' hd'.le he' c hc).trans hscale
  have hmass : 1-d≤‖(P n).mass u‖ := by
    have htmp := norm_sub_norm_le (P₀.mass u) ((P n).mass u)
    have htmp' := (htmp.trans (by rwa [norm_sub_rev] : ‖P₀.mass u-(P n).mass u‖≤d))
    rw [show ‖P₀.mass u‖=1 from P₀.mode_mass c hc] at htmp'
    linarith
  have hu : ‖P₀.energy u‖≤r := (Real.le_sqrt (norm_nonneg _) P₀.value_nonneg).2 (P₀.mode_energy c hc)
  have henergy : ‖(P n).energy u‖ ≤ r+d := by
    have htmp := (norm_sub_norm_le ((P n).energy u) (P₀.energy u)).trans hhE
    linarith
  refine ⟨(sub_pos.mpr hd.2).trans_le hmass,?_⟩
  calc
    _ ≤ (r+d)^2 := pow_le_pow_left₀ (norm_nonneg _) henergy _
    _ ≤ C*(1-d)^2 := by dsimp [f] at hd; linarith [hd.1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hd.2.le) hmass _) hC

end Frame

section LowerFrame
variable {V H K ι : Type*}
  [AddCommGroup V] [Module ℝ V] [Fintype ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def ModeCompactness (P : ℕ → MinmaxFrame V H K ι) (P₀ : MinmaxFrame V H K ι) : Prop :=
  ∀ r : ℕ→ℕ, Tendsto r atTop atTop → (∃ C, ∀ n, (P (r n)).value≤C) →
    ∃ s : ℕ→ℕ, Tendsto s atTop atTop ∧ ∃ U : ι→V,
      ∀ c, UnitCoefficients c →
        Tendsto (fun n => (P (r (s n))).mass (trialCombination (P (r (s n))).modes c))
          atTop (𝓝 (P₀.mass (trialCombination U c))) ∧
        WeakConvergence (fun n =>
          (P (r (s n))).energy (trialCombination (P (r (s n))).modes c))
          (P₀.energy (trialCombination U c))

theorem lower_value_from_chart_compactness
    (P : ℕ → MinmaxFrame V H K ι) (P₀ : MinmaxFrame V H K ι)
    (hcompact : ModeCompactness P P₀) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, P₀.value-ε ≤ (P n).value := by
  classical
  by_contra hh
  let C := P₀.value-ε
  have hfreq : ∃ᶠ n in atTop, (P n).value < C := by
    rw [Filter.Frequently]
    simpa only [not_lt, C] using hh
  choose r hr hr' using frequently_atTop.mp hfreq
  have hrT : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => hr n) tendsto_id
  obtain ⟨s,hs,U,hU⟩ := hcompact r hrT ⟨C,fun n => (hr' n).le⟩
  have hb : P₀.value ≤ C := by
    apply P₀.variational U C
    intro c hc
    let w := trialCombination U c
    have ht := (hU c hc).1.norm
    have hn : ‖P₀.mass w‖=1 := by
      apply tendsto_nhds_unique (f:=fun n : ℕ => ‖(P (r (s n))).mass
        (trialCombination (P (r (s n))).modes c)‖) ht
      simpa only [MinmaxFrame.mode_mass _ c hc] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
    have hL := weak_energy_le_of_mass_limit _ _ (fun _ => (1:ℝ)) 1 C
      (hU c hc).2 tendsto_const_nhds (Eventually.of_forall (fun n =>
        ((P (r (s n))).mode_energy c hc).trans (by simpa using (hr' (s n)).le)))
    rw [show ‖P₀.mass (trialCombination U c)‖=1 from hn]
    exact ⟨one_pos, by simpa using hL⟩
  dsimp [C] at hb
  linarith

theorem fixed_index_value_convergence
    (P : ℕ → MinmaxFrame V H K ι) (P₀ : MinmaxFrame V H K ι)
    (hm : ∀ u, Tendsto (fun n => (P n).mass u) atTop (𝓝 (P₀.mass u)))
    (he : ∀ u, Tendsto (fun n => (P n).energy u) atTop (𝓝 (P₀.energy u)))
    (hcompact : ModeCompactness P P₀) :
    Tendsto (fun n => (P n).value) atTop (𝓝 P₀.value) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε' : 0<ε/2 := by positivity
  have hu := upper_value_of_fixed_trials P P₀ hm he _ hε'
  have hl := lower_value_from_chart_compactness P P₀ hcompact _ hε'
  apply eventually_atTop.mp
  filter_upwards [hu,hl] with n hn hm'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end LowerFrame
end RobinSmoothing
