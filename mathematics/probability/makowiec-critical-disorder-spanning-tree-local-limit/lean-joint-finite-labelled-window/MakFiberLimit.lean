import MakRandomTransfer
import MakProjectionRemovalDep
open Set Filter Finset MeasureTheory
open scoped ENNReal Topology
namespace MakWindow
variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A fixed measurable window fiber. The supplied local limit is only for
the bounded-degree and positive-mass matrices. The two errors are removed
by actual transport witnesses rather than assuming convergence of either
the full current kernel or the marked observations. -/
theorem fiber_from_visible_errors {V : ℕ→Type*} [∀ n,DecidableEq (V n)]
    (K : ℕ→Ω→I→I→ℝ) (Kε : ℕ→ℕ→Ω→I→I→ℝ) (K₀ : Ω→I→I→ℝ)
    (K₀ε : ℕ→Ω→I→I→ℝ)
    (Q : ℕ→ℕ→ℕ→Ω→I→I→ℝ) (Q₀ : ℕ→ℕ→Ω→I→I→ℝ)
    (hLocal : ∀ k m,TendstoInMeasure μ (Q k m) atTop (Q₀ k m))
    (B B₂ : ∀ n,Ω→V n→Finset (V n)) (o : ∀ n,Ω→V n) (ep : ∀ n,Ω→I→V n)
    (regErr : ∀ _ n,Ω→V n→ℝ≥0∞)
    (hRegView : ∀ k n,WindowVisibility μ (K n) (Kε k n) (B n) (B₂ n) (o n) (ep n) (regErr k n))
    (hRegMean : ∀ δ>(0:ℝ≥0∞),∀ᶠ k in atTop,∀ᶠ n in atTop,
      (∫⁻ ω,regErr k n ω (o n ω) ∂μ)≤δ)
    (hReg₀ : TendstoInMeasure μ K₀ε atTop K₀)
    (sz : ℕ→ℕ→ℝ≥0∞) (sz₀ : ℕ→ℝ≥0∞)
    (hSz : ∀ δ>(0:ℝ≥0∞),∃ M,sz₀ M≤δ ∧ ∀ᶠ n in atTop,sz M n≤δ)
    (hSzId : ∀ M n,sz M n = μ {ω | M<(B₂ n ω (o n ω)).card})
    (gone : ℕ→ℕ→ℝ≥0∞) (gone₀ : ℕ→ℝ≥0∞)
    (err : ℕ→ℕ→ℕ→ℝ≥0∞) (err₀ : ℕ→ℕ→ℝ≥0∞)
    (hSmall : ∀ k δ,0<δ → ∃ m,gone₀ m≤δ ∧ err₀ k m≤δ ∧
      ∀ᶠ n in atTop,gone m n≤δ ∧ err k m n≤δ)
    (hFinDel : ∀ k m n M t,0<t →
      μ {ω | t≤dist (Kε k n ω) (Q k m n ω)} ≤
        (sz M n+sz M n)+(M:ℝ≥0∞)*(gone m n+err k m n/ENNReal.ofReal t))
    (hLimDel : ∀ k m M t,0<t →
      μ {ω | t≤dist (Q₀ k m ω) (K₀ε k ω)} ≤
        (sz₀ M+sz₀ M)+(M:ℝ≥0∞)*(gone₀ m+err₀ k m/ENNReal.ofReal t))
    (g : ℕ→Ω→I→Bool) (g₀ : Ω→I→Bool)
    (env : ℕ→MeasurableSpace Ω) (env₀ : MeasurableSpace Ω)
    (he : ∀ n,env n≤mΩ) (he₀ : env₀≤mΩ)
    (hmark : ∀ n i, @Measurable Ω Bool mΩ inferInstance (fun ω => g n ω i))
    (hmark₀ : ∀ i, @Measurable Ω Bool mΩ inferInstance (fun ω => g₀ ω i))
    (hG : ∀ n, @HasConditionalTransfer I _ Ω mΩ μ (g n) (K n) (env n))
    (hG₀ : @HasConditionalTransfer I _ Ω mΩ μ g₀ K₀ env₀)
    (hKMeas : ∀ n, @AEStronglyMeasurable Ω (I→I→ℝ) _ mΩ mΩ (K n) μ)
    (hKi : ∀ n A, Integrable (fun ω => minor A (K n ω)) μ)
    (hKi₀ : ∀ A, Integrable (fun ω => minor A (K₀ ω)) μ)
    (hKb : ∀ n A, ∀ᵐ ω ∂μ, |minor A (K n ω)|≤1)
    (hKb₀ : ∀ A, ∀ᵐ ω ∂μ, |minor A (K₀ ω)|≤1)
    (f : ℕ→Ω→ℝ) (f₀ : Ω→ℝ) (C : ℝ) (hC : 0≤C)
    (hF : ∀ n, @Measurable Ω ℝ (env n) inferInstance (f n))
    (hF₀ : @Measurable Ω ℝ env₀ inferInstance f₀)
    (hB : ∀ n ω, |f n ω|≤C) (hB₀ : ∀ ω, |f₀ ω|≤C)
    (hTf : ∀ᵐ ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω)))
    (A D : Finset I) :
    Tendsto (fun n => ∫ ω,f n ω * oneIf (includes (g n) A ω ∧ absent (g n) D ω) ∂μ)
      atTop (𝓝 (∫ ω,f₀ ω * oneIf (includes g₀ A ω ∧ absent g₀ D ω) ∂μ)) := by
  letI : MeasurableSpace Ω := mΩ
  have hSzR (δ : ℝ≥0∞) (hd : 0<δ) :
      ∃ M,∀ᶠ n in atTop,μ {ω | M<(B₂ n ω (o n ω)).card}≤δ := by
    obtain ⟨M,_,hM⟩ := hSz δ hd
    exact ⟨M,by simpa only [hSzId] using hM⟩
  have hReg := choose_projection_removal_dependent K Kε K₀ K₀ε B B₂ o ep regErr
     hRegView hSzR hRegMean hReg₀
  have hDel (k : ℕ) := choose_deletion_with_bad (Kε k) (K₀ε k) (Q k) (Q₀ k)
    sz sz₀ gone gone₀ (err k) (err₀ k) hSz (hSmall k) (hFinDel k) (hLimDel k)
  exact mark_pattern_after_two_removals K Kε K₀ K₀ε Q Q₀ hLocal hDel hReg
    g g₀ env env₀ he he₀ hmark hmark₀ hG hG₀ hKMeas hKi hKi₀ hKb hKb₀
    f f₀ C hC hF hF₀ hB hB₀ hTf A D

end MakWindow
