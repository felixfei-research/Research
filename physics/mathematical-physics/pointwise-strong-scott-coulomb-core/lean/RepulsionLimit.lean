import SmoothedCoulombJets

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ScottTagged

noncomputable section

theorem singular_radius_pos (c x : Point) (h : x≠c) : 0<radius 0 c x := by
  have hneq : ∃ i, x i≠c i := by
    by_contra! hh
    exact h (funext hh)
  obtain ⟨i,hi⟩ := hneq
  have hsingle : (x i-c i)^2≤∑ j,(x j-c j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j - c j)) (Finset.mem_univ i)
  apply Real.sqrt_pos.mpr
  unfold sqRad
  have hp := (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)).trans_le hsingle
  simpa using hp

theorem radius_singular_le (τ : ℝ) (c x : Point) : radius 0 c x≤radius τ c x := by
  apply Real.sqrt_le_sqrt
  unfold sqRad
  nlinarith only [sq_nonneg τ]

theorem smooth_bounded_by_singular {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ)
    (c x : Point) (hneq : x≠c) :
    0≤potential s τ c x ∧ potential s τ c x≤potential s 0 c x := by
  unfold potential
  exact ⟨div_nonneg hs (radius_pos hτ c x).le,
    div_le_div_of_nonneg_left hs (singular_radius_pos c x hneq) (radius_singular_le τ c x)⟩

theorem smooth_tendsto_singular (s : ℝ) (c x : Point) (hneq : x≠c)
    (τ : ℕ→ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => potential s (τ n) c x) atTop (𝓝 (potential s 0 c x)) := by
  have hr : ContinuousAt (fun z => radius z c x) 0 := by
    unfold radius sqRad
    fun_prop
  have hp : ContinuousAt (fun z => potential s z c x) 0 := by
    unfold potential
    exact continuousAt_const.div hr (singular_radius_pos c x hneq).ne'
  exact hp.tendsto.comp hτ

variable {ι : Type*} [Fintype ι]

def repulsion (s τ : ℝ) (c : ι→Point) (x : Point) : ℝ :=
  ∑ j, potential s τ (c j) x

theorem repulsion_bounded {s τ : ℝ} (hs : 0≤s) (hτ : 0<τ)
    (c : ι→Point) (x : Point) (hneq : ∀ j,x≠c j) :
    0≤repulsion s τ c x ∧ repulsion s τ c x≤repulsion s 0 c x := by
  unfold repulsion
  exact ⟨Finset.sum_nonneg (fun j _ => (smooth_bounded_by_singular hs hτ _ _ (hneq j)).1),
    Finset.sum_le_sum (fun j _ => (smooth_bounded_by_singular hs hτ _ _ (hneq j)).2)⟩

theorem repulsion_tendsto (s : ℝ) (c : ι→Point) (x : Point)
    (hneq : ∀ j, x≠c j) (τ : ℕ→ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => repulsion s (τ n) c x) atTop (𝓝 (repulsion s 0 c x)) := by
  classical
  unfold repulsion
  have h (T : Finset ι) : Tendsto (fun n => ∑ j ∈ T, potential s (τ n) (c j) x)
      atTop (𝓝 (∑ j ∈ T, potential s 0 (c j) x)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj hT =>
      simp only [Finset.sum_insert hj]
      exact (smooth_tendsto_singular s (c j) x (hneq j) τ hτ).add hT
  exact h Finset.univ

/-- The fixed-finite-system membership from tag Hardy is represented by
integrability of W² times the squared norm. No upper bound uniform in the
number of spectator centers or in sN is requested or used. -/
theorem repulsion_product_L2_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {s : ℝ} (hs : 0≤s)
    (τ : ℕ→ℝ) (hτpos : ∀ n, 0<τ n) (hτ : Tendsto τ atTop (𝓝 0))
    (x : Ω→Point) (c : Ω→ι→Point) (g : Ω→ℝ)
    (hneq : ∀ᵐ ω ∂μ, ∀ j,x ω≠c ω j)
    (hg : ∀ᵐ ω ∂μ, 0≤g ω)
    (hdom : Integrable (fun ω => (repulsion s 0 (c ω) (x ω))^2*g ω) μ)
    (hF : ∀ n, AEStronglyMeasurable
      (fun ω => (repulsion s (τ n) (c ω) (x ω)-repulsion s 0 (c ω) (x ω))^2*g ω) μ) :
    Tendsto (fun n => ∫ ω, (repulsion s (τ n) (c ω) (x ω)-
      repulsion s 0 (c ω) (x ω))^2*g ω ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := μ) (f := fun _ : Ω => (0:ℝ))
    (fun ω => (repulsion s 0 (c ω) (x ω))^2*g ω) hF hdom
    (by
      intro n
      filter_upwards [hneq,hg] with ω hn hgω
      obtain ⟨h0,h1⟩ := repulsion_bounded hs (hτpos n) (c ω) (x ω) hn
      let a := repulsion s (τ n) (c ω) (x ω)
      let b := repulsion s 0 (c ω) (x ω)
      have hab : (a-b)^2≤b^2 := by
        have ha : 0≤a := h0
        have hle : a≤b := h1
        have hp := mul_nonneg ha (show 0≤2*b-a by linarith)
        nlinarith only [hp]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgω)]
      exact mul_le_mul_of_nonneg_right hab hgω)
    (by
      filter_upwards [hneq] with ω hn
      have hh := repulsion_tendsto s (c ω) (x ω) hn τ hτ
      have hc : Tendsto (fun _ : ℕ=>repulsion s 0 (c ω) (x ω)) atTop
          (𝓝 (repulsion s 0 (c ω) (x ω))) := tendsto_const_nhds
      have hcg : Tendsto (fun _ : ℕ=>g ω) atTop (𝓝 (g ω)) := tendsto_const_nhds
      have hd := (hh.sub hc).pow 2
      simpa using hd.mul hcg)
  simpa using h

end
end ScottTagged
