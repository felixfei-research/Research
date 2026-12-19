import MakLiteralChartSampled
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

structure MarkedWindowTransport (μ : Measure Ω) {V : Type*} [DecidableEq V]
    (o : Ω→V) (B B₂ : Ω→V→Finset V) (bad : ℕ→Ω→V→Prop) : Prop where
  symm : ∀ ω x y,y∈B ω x→x∈B ω y
  via : ∀ ω x y,y∈B ω x→B ω y⊆B₂ ω x
  badMeas : ∀ R, MeasurableSet {ω | bad R ω (o ω)}
  wholeMeas : ∀ R M, MeasurableSet {ω | (B₂ ω (o ω)).card≤M ∧ ∃ y∈B ω (o ω),bad R ω y}
  transport : ∀ R M,
    (∫⁻ ω,∑' j,windowBadMass B B₂ (bad R) M ω (o ω) j ∂μ) =
      ∫⁻ ω,∑' i,windowBadMass B B₂ (bad R) M ω i (o ω) ∂μ

theorem MarkedWindowTransport.bad_probability (μ : Measure Ω) {V : Type*} [DecidableEq V]
    (o : Ω→V) (B B₂ : Ω→V→Finset V) (bad : ℕ→Ω→V→Prop)
    (h : MarkedWindowTransport μ o B B₂ bad) (R M : ℕ) :
    μ {ω | ∃ y∈B ω (o ω),bad R ω y} ≤
      μ {ω | M<(B₂ ω (o ω)).card}+(M:ℝ≥0∞)*μ {ω | bad R ω (o ω)} := by
  classical
  let e (ω : Ω) (v : V) : ℝ≥0∞ := if bad R ω v then 1 else 0
  have hm : Measurable (fun ω => e ω (o ω)) := Measurable.ite (h.badMeas R) measurable_const measurable_const
  have he (ω v) : (1:ℝ≥0∞)≤e ω v ↔ bad R ω v := by by_cases hh : bad R ω v <;> simp [e,hh]
  have ht := rooted_window_bad_probability μ o B B₂ h.symm h.via e 1 one_ne_zero
    ENNReal.one_ne_top hm M (by simpa only [he] using h.wholeMeas R M) (by simpa only [he] using h.transport R M)
  have hh : (∫⁻ ω,e ω (o ω) ∂μ) = μ {ω | bad R ω (o ω)} := by
    rw [←lintegral_indicator_one (h.badMeas R)]
    rfl
  simpa only [div_one,he,hh] using ht

theorem choose_visible_marked_cost_cut
    (μ : Measure Ω) {V : ℕ→Type*} {V₀ : Type*} [∀ n,DecidableEq (V n)] [DecidableEq V₀]
    (o : ∀ n,Ω→V n) (B B₂ : ∀ n,Ω→V n→Finset (V n))
    (o₀ : Ω→V₀) (B₀ B₂₀ : Ω→V₀→Finset V₀)
    (bad : ∀ n,ℕ→Ω→V n→Prop) (bad₀ : ℕ→Ω→V₀→Prop)
    (h : ∀ n,MarkedWindowTransport μ (o n) (B n) (B₂ n) (bad n))
    (h₀ : MarkedWindowTransport μ o₀ B₀ B₂₀ bad₀)
    (ht : ∀ δ>0,∃ M, μ {ω | M<(B₂₀ ω (o₀ ω)).card}≤δ ∧
      ∀ᶠ n in atTop,μ {ω | M<(B₂ n ω (o n ω)).card}≤δ)
    (hbad : ∀ δ>0,∀ᶠ R in atTop,∀ᶠ n in atTop, μ {ω | bad n R ω (o n ω)}≤δ)
    (hbad₀ : Tendsto (fun R => μ {ω | bad₀ R ω (o₀ ω)}) atTop (𝓝 0))
    (a : ℕ) (δ : ℝ≥0∞) (hδ : 0<δ) :
    ∃ R≥a, μ {ω | ∃ y∈B₀ ω (o₀ ω),bad₀ R ω y}≤δ ∧
      ∀ᶠ n in atTop,μ {ω | ∃ y∈B n ω (o n ω),bad n R ω y}≤δ := by
  have hδ₂ : 0<δ/2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨M,hM₀,hM⟩ := ht (δ/2) hδ₂
  let D : ℝ≥0∞ := (M:ℝ≥0∞)+1
  have hd : D≠0 := by simp [D]
  have ht : D≠∞ := by simp [D]
  let q := δ/2/D
  have hq : 0<q := ENNReal.div_pos hδ₂.ne' ht
  have hb₀ := (ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mp hbad₀) q hq
  obtain ⟨R,hR,hR₀,hR'⟩ := ((eventually_ge_atTop a).and (hb₀.and (hbad q hq))).exists
  have hq' (u : ℝ≥0∞) (hu : u≤q) : (M:ℝ≥0∞)*u≤δ/2 := by
    calc
      _ ≤ D*q := mul_le_mul' le_self_add hu
      _ = δ/2 := by rw [mul_comm,ENNReal.div_mul_cancel hd ht]
  refine ⟨R,hR,?_,?_⟩
  · exact (h₀.bad_probability μ _ _ _ _ R M).trans
      ((add_le_add hM₀ (hq' _ hR₀)).trans_eq (ENNReal.add_halves δ))
  · filter_upwards [hM,hR'] with n hn hn'
    exact ((h n).bad_probability μ _ _ _ _ R M).trans
      ((add_le_add hn (hq' _ hn')).trans_eq (ENNReal.add_halves δ))
end MakWindow
