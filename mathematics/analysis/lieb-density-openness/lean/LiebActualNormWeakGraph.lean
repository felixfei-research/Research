import LiebActualHilbertRegularizationRemoval

/-! Exact L² and weak Sobolev graph version of the Hilbert-norm closure.
The physical regularized weak chain rule is an explicit hypothesis,
not a theorem about arbitrary supplied derivative tests. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
noncomputable section
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

theorem actual_toLp_squared_difference
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (f g : X→H) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f-hg.toLp g‖^2=∫ x,‖f x-g x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp] with x hx hfx hgx
  change (hf.toLp f-hg.toLp g) x=(hf.toLp f) x-(hg.toLp g) x at hx
  rw [hx,hfx,hgx,real_inner_self_eq_norm_sq]

theorem actual_toLp_strong_from_squared_integral
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (f : ℕ→X→H) (g : X→H) (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n=>∫ x,‖f n x-g x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>(hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hEq (n) := actual_toLp_squared_difference μ (f n) g (hf n) hg
  have hSq : Tendsto (fun n=>‖(hf n).toLp (f n)-hg.toLp g‖^2) atTop (𝓝 0) := by
    simp_rw [hEq]
    exact h
  have hReal := (Real.continuous_sqrt.tendsto _).comp hSq
  have he : ((fun x : ℝ=>Real.sqrt x) ∘ (fun n=>‖(hf n).toLp (f n)-hg.toLp g‖^2))=
      (fun n=>‖(hf n).toLp (f n)-hg.toLp g‖) := by
    funext n
    exact Real.sqrt_sq (norm_nonneg _)
  rw [he,Real.sqrt_zero] at hReal
  exact hReal

def regularizedNormLp {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (u : Lp H 2 μ) (ε : ℝ) (hε : 0<ε) : Lp ℝ 2 μ := by
  let f (x : X) := actualRegularizedHilbertNorm ε (u x)
  have hum := Lp.aestronglyMeasurable u
  have hQ : AEStronglyMeasurable (fun x=>‖u x‖^2+ε^2) μ := (hum.norm.pow 2).add aestronglyMeasurable_const
  have hM : AEStronglyMeasurable f μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hQ).sub aestronglyMeasurable_const
  have hB : ∀ᵐ x ∂μ,‖f x‖≤1*‖u x‖ := by
    filter_upwards [] with x
    have h := actual_Hilbert_norm_regularized_value ε hε.le (u x)
    change ‖actualRegularizedHilbertNorm ε (u x)‖≤_
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1,one_mul] using h.2.1
  exact ((Lp.memLp u).of_le_mul hM hB).toLp f

def normLp {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (u : Lp H 2 μ) : Lp ℝ 2 μ :=
  (Lp.memLp u).norm.toLp (fun x=>‖u x‖)

def normalizedGradientLp {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (u w : Lp H 2 μ) : Lp ℝ 2 μ := by
  let f (x : X) := inner ℝ (actualHilbertDirection (u x)) (w x)
  have hM : AEStronglyMeasurable f μ := (actual_Hilbert_direction_measurable μ u (Lp.aestronglyMeasurable u)).inner (Lp.aestronglyMeasurable w)
  have hB : ∀ᵐ x ∂μ,‖f x‖≤1*‖w x‖ := by
    filter_upwards [] with x
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (actual_Hilbert_direction_bound (u x)) (norm_nonneg _))
  exact ((Lp.memLp w).of_le_mul hM hB).toLp f

def regularizedGradientLp {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure X) (u w : Lp H 2 μ) (ε : ℝ) (hε : 0<ε) : Lp ℝ 2 μ := by
  let f (x : X) := inner ℝ (actualRegularizedHilbertDirection ε (u x)) (w x)
  have hM : AEStronglyMeasurable f μ :=
    (actual_regularized_Hilbert_direction_measurable μ u (Lp.aestronglyMeasurable u) ε).inner (Lp.aestronglyMeasurable w)
  have hB : ∀ᵐ x ∂μ,‖f x‖≤1*‖w x‖ := by
    filter_upwards [] with x
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (actual_regularized_Hilbert_direction_bound ε hε (u x)) (norm_nonneg _))
  exact ((Lp.memLp w).of_le_mul hM hB).toLp f

theorem actual_regularizedNormLp_tendsto
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (u : Lp H 2 μ) (ε : ℕ→ℝ)
    (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>regularizedNormLp μ u (ε n) (hε n)) atTop (𝓝 (normLp μ u)) := by
  have hI : Integrable (fun x=>‖u x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have h := actual_Hilbert_regularized_value_L2 μ u (Lp.aestronglyMeasurable u) hI ε hε hεL
  have hReal : Tendsto (fun n=>∫ x,‖actualRegularizedHilbertNorm (ε n) (u x)-‖u x‖‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using h
  unfold regularizedNormLp normLp
  exact actual_toLp_strong_from_squared_integral μ _ _ _ _ hReal

theorem actual_regularizedGradientLp_tendsto
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure X) (u w : Lp H 2 μ) (ε : ℕ→ℝ)
    (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>regularizedGradientLp μ u w (ε n) (hε n)) atTop (𝓝 (normalizedGradientLp μ u w)) := by
  have hI : Integrable (fun x=>‖w x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have h := actual_Hilbert_regularized_gradient_L2 μ u w (Lp.aestronglyMeasurable u)
    (Lp.aestronglyMeasurable w) hI ε hε hεL
  have hReal : Tendsto (fun n=>∫ x,‖inner ℝ (actualRegularizedHilbertDirection (ε n) (u x)) (w x)-
    inner ℝ (actualHilbertDirection (u x)) (w x)‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using h
  unfold regularizedGradientLp normalizedGradientLp
  exact actual_toLp_strong_from_squared_integral μ _ _ _ _ hReal

theorem actual_norm_weak_graph_from_regularized_realization
    {X H T : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (μ : Measure X) (u : Lp H 2 μ) (du : Fin d→Lp H 2 μ)
    (value : T→L2State (G:=ℝ) μ) (derivative : Fin d→T→L2State (G:=ℝ) μ)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0))
    (hWeak : ∀ n j φ,⟪derivative j φ,regularizedNormLp μ u (ε n) (hε n)⟫+
      ⟪value φ,regularizedGradientLp μ u (du j) (ε n) (hε n)⟫=0) :
    ∀ j φ,⟪derivative j φ,normLp μ u⟫+⟪value φ,normalizedGradientLp μ u (du j)⟫=0 :=
  actual_weak_sobolev_strong_graph_limit μ value derivative
    (fun n=>regularizedNormLp μ u (ε n) (hε n))
    (fun n j=>regularizedGradientLp μ u (du j) (ε n) (hε n))
    (normLp μ u) (fun j=>normalizedGradientLp μ u (du j))
    (actual_regularizedNormLp_tendsto μ u ε hε hεL)
    (fun j=>actual_regularizedGradientLp_tendsto μ u (du j) ε hε hεL) hWeak

#print axioms actual_toLp_squared_difference
#print axioms actual_toLp_strong_from_squared_integral
#print axioms actual_regularizedNormLp_tendsto
#print axioms actual_regularizedGradientLp_tendsto
#print axioms actual_norm_weak_graph_from_regularized_realization
end
end LiebFiniteSpinSewing
