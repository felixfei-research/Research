import MakLiteralLabels
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩

/-- Convergence of the actual variable-shape finite rooted cost-window
observation, carrying all bond labels and all simultaneous Gibbs/forest marks.
The conditional laws and standard unmarked network interfaces remain explicit. -/
theorem actual_joint_label_mark_window
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n)
    (g : Ω→PWVertex→ℕ→ℝ) (b : ℕ→ℝ) (b₀ : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (hb : Tendsto b atTop (𝓝 b₀)) (hB : ∀ n,0≤b n) (hX : ∀ n ω f,0≤c n ω f)
    (hB₀ : 0≤b₀) (hX₀ : ∀ ω f,0≤pwCost (g ω) f)
    (hc : ∀ n f,Measurable (fun ω => c n ω f)) (ho : ∀ n i,MeasurableSet {ω | o n ω=i})
    (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (e : ∀ n,Ω→finiteRelabel n) (he : ∀ n,Measurable (e n))
    (S : ℕ→ℝ) (r : ℕ→ℕ) (obs obs₂ Rmin : ℕ) (hObs : S obs≤Rmin)
    (hObsS : S obs₂=S obs) (hObsr : r obs₂=r obs+r obs)
    (hCharts : ∀ᵐ ω ∂μ,∀ m,∀ᶠ n in atTop,originalUnmarkedPatch c o g arr S r n ω m (e n ω))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (hFresh : ∀ R : ℕ,∀ᵐ ω ∂μ,∀ f,pwCost (g ω) f≠R)
    (L A : ℕ→ℝ) (hL : ∀ R,0≤L R) (hA : ∀ R,0≤A R) (hL0 : Tendsto L atTop (𝓝 0))
    (tree : ∀ n,Ω→SimpleGraph (vertexAt n)) (mark₀ : Ω→PWEdge→Bool)
    (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ}) (env₀ : {m : MeasurableSpace Ω // m≤mΩ}) :
    let X n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
    let Y := pwitEnv g b₀ arr hs hB₀ hX₀ hg
    let F (Q : BondShape) n := finitePhysicalFiber μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
      (e n) (he n) (S obs) (r obs) Rmin hObs Q
    let G (Q : BondShape) := pwitPhysicalFiber μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q
    (∀ Q n,FiberMassIdentities μ (X n) (F Q n)) → (∀ Q,FiberMassIdentities μ Y (G Q)) →
    (∀ R,∀ᶠ n in atTop,(∫⁻ ω,(X n).longCost R ω ∂μ)≤ENNReal.ofReal (L R) ∧
      Integrable (fun ω => ((X n).degree R ω:ℝ)^2) μ ∧ (∫ ω,((X n).degree R ω:ℝ)^2 ∂μ)≤A R) →
    (∀ R,(∫⁻ ω,Y.longCost R ω ∂μ)≤ENNReal.ofReal (L R) ∧
      Integrable (fun ω => (Y.degree R ω:ℝ)^2) μ ∧ (∫ ω,(Y.degree R ω:ℝ)^2 ∂μ)≤A R) →
    (∀ R D n,(∫⁻ ω,∑' j,(X n).degreeMass R D ω (o n ω) j ∂μ) =
      ∫⁻ ω,∑' i,(X n).degreeMass R D ω i (o n ω) ∂μ) →
    (∀ R D,(∫⁻ ω,∑' j,Y.degreeMass R D ω [] j ∂μ) = ∫⁻ ω,∑' i,Y.degreeMass R D ω i [] ∂μ) →
    (∀ k R D n,(∫⁻ ω,∑' j,actualDeletedEdgeMass (X n).N ((X n).keep R D) (εSeq k) ω (o n ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedEdgeMass (X n).N ((X n).keep R D) (εSeq k) ω i (o n ω) ∂μ) →
    (∀ k R D,(∫⁻ ω,∑' j,actualDeletedEdgeMass Y.N (Y.keep R D) (εSeq k) ω [] j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedEdgeMass Y.N (Y.keep R D) (εSeq k) ω i [] ∂μ) →
    (∀ ε>0,∀ R D n,(∫⁻ ω,∑' j,actualDeletedVertexMass (X n).N ((X n).keep R D) ε ω (o n ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass (X n).N ((X n).keep R D) ε ω i (o n ω) ∂μ) →
    (∀ ε>0,∀ R D,(∫⁻ ω,∑' j,actualDeletedVertexMass Y.N (Y.keep R D) ε ω [] j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass Y.N (Y.keep R D) ε ω i [] ∂μ) →
    (∀ n k,(∫⁻ ω,incidentProjectionLoss ((X n).N ω) (εSeq k) (o n ω) ∂μ) =
      ∫⁻ ω,uniformRootAverage (incidentProjectionLoss ((X n).N ω) (εSeq k)) ∂μ) →
    (∀ n k,(∫ ω,(∑ i : vertexAt n,rootMass ((X n).N ω) i (εSeq k))/(Fintype.card (vertexAt n):ℝ) ∂μ) =
      ∫ ω,rootMass ((X n).N ω) (o n ω) (εSeq k) ∂μ) →
    (∀ n,∀ᵐ ω ∂μ,(tree n ω).IsTree) →
    (∀ n i,Measurable (fun ω => treeMark (tree n) ω i)) →
    (∀ i,Measurable (fun ω => mark₀ ω i)) →
    (∀ n,@HasConditionalTransfer (Sym2 (vertexAt n)) _ Ω mΩ μ (treeMark (tree n))
      (fun ω => wiredKernel ((X n).N ω)) (env n).val) →
    (@HasConditionalTransfer PWEdge _ Ω mΩ μ mark₀ (fun ω => wiredKernel (Y.N ω)) env₀.val) →
    (∀ n ω A,|minor A (wiredKernel ((X n).N ω))|≤1) →
    (∀ ω A,|minor A (wiredKernel (Y.N ω))|≤1) →
    (∀ Q n f,@MeasurableSet Ω (env n).val {ω | (F Q n).choices ω=f}) →
    (∀ Q f,@MeasurableSet Ω env₀.val {ω | (G Q).choices ω=f}) →
    let Sₙ n ω := chartBondPairs (actualFinitePatch c o S r n obs ω) (e n ω)
    let S₀ ω := chartBondPairs (actualLimitPatch g arr S r obs ω) (Function.Embedding.refl _)
    let Lₙ (Q : BondShape) n ω (i : FiberIndex Q) :=
      embeddedPairCost c ω (fun j => e j ω) i.val.1 i.val.2 n
    let L₀ (Q : BondShape) ω (i : FiberIndex Q) := pwCost (g ω) (realPWITBond i.val)
    (∀ n Q,@MeasurableSet Ω (env n).val {ω | Sₙ n ω=Q}) →
    (∀ Q,@MeasurableSet Ω env₀.val {ω | S₀ ω=Q}) →
    (∀ Q n i,@Measurable Ω ℝ (env n).val _ (fun ω => Lₙ Q n ω i)) →
    (∀ Q i,@Measurable Ω ℝ env₀.val _ (fun ω => L₀ Q ω i)) →
    ∀ (Φ : (Q : BondShape)→(FiberIndex Q→ℝ)→(FiberIndex Q→Bool)→ℝ)
      (C : ℝ), 0≤C →
      (∀ Q σ, Continuous (fun x => Φ Q x σ)) →
      (∀ Q x σ, |Φ Q x σ|≤C) →
      Tendsto (fun n => ∫ ω,Φ (Sₙ n ω) (Lₙ (Sₙ n ω) n ω)
        (optionalMark (F (Sₙ n ω) n).choices (treeMark (tree n)) ω) ∂μ) atTop
        (𝓝 (∫ ω,Φ (S₀ ω) (L₀ (S₀ ω) ω)
          (optionalMark (G (S₀ ω)).choices mark₀ ω) ∂μ)) := by
  classical
  dsimp only
  intro hMass hMass₀ hMom hMom₀ hD hD₀ hE hE₀ hV hV₀ hRoot hRoot' hTree hmark hmark₀
    hLaw hLaw₀ hKb hKb₀ hChoice hChoice₀ hS hS₀ hLₙ hL₀ Φ C hC hΦ hBound
  let F (Q : BondShape) n := finitePhysicalFiber μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
    (e n) (he n) (S obs) (r obs) Rmin hObs Q
  let G (Q : BondShape) := pwitPhysicalFiber μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q
  let Sₙ n ω := chartBondPairs (actualFinitePatch c o S r n obs ω) (e n ω)
  let S₀ ω := chartBondPairs (actualLimitPatch g arr S r obs ω) (Function.Embedding.refl _)
  let Lₙ (Q : BondShape) n ω (i : FiberIndex Q) :=
    embeddedPairCost c ω (fun j => e j ω) i.val.1 i.val.2 n
  let L₀ (Q : BondShape) ω (i : FiberIndex Q) := pwCost (g ω) (realPWITBond i.val)
  let Mₙ (Q : BondShape) n := optionalMark (F Q n).choices (treeMark (tree n))
  let M₀ (Q : BondShape) := optionalMark (G Q).choices mark₀
  have hSM (n) : Measurable (Sₙ n) := by
    apply measurable_to_countable'
    intro Q
    exact (env n).property _ (hS n Q)
  have hSM₀ : Measurable S₀ := by
    apply measurable_to_countable'
    intro Q
    exact env₀.property _ (hS₀ Q)
  have heq : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,Sₙ n ω=S₀ ω := by
    filter_upwards [hCharts] with ω hω
    exact exact_chart_shape c o g arr e S r obs ω hω
  have hm (Q n i) : Measurable (fun ω => Mₙ Q n ω i) :=
    optional_projection_entry_meas (F Q n).choices _ (fun f => (env n).property _ (hChoice Q n f)) (hmark n) i
  have hm₀ (Q i) : Measurable (fun ω => M₀ Q ω i) :=
    optional_projection_entry_meas (G Q).choices _ (fun f => env₀.property _ (hChoice₀ Q f)) hmark₀ i
  have hln (Q n) : @Measurable Ω (FiberIndex Q→ℝ) (env n).val _ (Lₙ Q n) :=
    @measurable_pi_lambda Ω (FiberIndex Q) (fun _ => ℝ) (env n).val _ _ (hLₙ Q n)
  have hl₀ (Q) : @Measurable Ω (FiberIndex Q→ℝ) env₀.val _ (L₀ Q) :=
    @measurable_pi_lambda Ω (FiberIndex Q) (fun _ => ℝ) env₀.val _ _ (hL₀ Q)
  change Tendsto (fun n => ∫ ω,Φ (Sₙ n ω) (Lₙ (Sₙ n ω) n ω) (Mₙ (Sₙ n ω) n ω) ∂μ)
    atTop (𝓝 (∫ ω,Φ (S₀ ω) (L₀ (S₀ ω) ω) (M₀ (S₀ ω) ω) ∂μ))
  have hT (Q : BondShape) (n : ℕ) :
      Measurable (fun ω => Φ Q (Lₙ Q n ω) (Mₙ Q n ω)) := by
    apply measurable_chosen_row (fun ω σ => Φ Q (Lₙ Q n ω) σ) (Mₙ Q n)
    · exact fun σ => (hΦ Q σ).measurable.comp ((hln Q n).mono (env n).property le_rfl)
    · intro σ
      exact (measurable_pi_lambda _ (hm Q n)) (measurableSet_singleton σ)
  have hT₀ (Q : BondShape) :
      Measurable (fun ω => Φ Q (L₀ Q ω) (M₀ Q ω)) := by
    apply measurable_chosen_row (fun ω σ => Φ Q (L₀ Q ω) σ) (M₀ Q)
    · exact fun σ => (hΦ Q σ).measurable.comp ((hl₀ Q).mono env₀.property le_rfl)
    · intro σ
      exact (measurable_pi_lambda _ (hm₀ Q)) (measurableSet_singleton σ)
  apply labelled_shape_observation Sₙ S₀ hSM hSM₀ heq
    (fun Q n ω => Φ Q (Lₙ Q n ω) (Mₙ Q n ω))
    (fun Q ω => Φ Q (L₀ Q ω) (M₀ Q ω)) hT hT₀ C hC
    (fun Q n ω => hBound Q _ _) (fun Q ω => hBound Q _ _)
  · intro Q
    refine labelled_fiber_test (Mₙ Q) (M₀ Q) (hm Q) (hm₀ Q)
      (fun n => {ω | Sₙ n ω=Q}) {ω | S₀ ω=Q} (Lₙ Q) (L₀ Q) env env₀
      (fun n => hS n Q) (hS₀ Q) (hln Q) (hl₀ Q) ?_ ?_ (Φ Q) (hΦ Q) C hC (hBound Q) ?_
    · filter_upwards [heq] with ω hω
      exact hω.mono fun n hn => by simp [hn]
    · filter_upwards [hCharts] with ω hω hq
      exact exact_chart_labels c o g arr e S r obs ω hω hSchedule Q hq
    · intro f f₀ hf hf₀ hb' hb₀' ht U V
      exact actual_marked_window_fiber μ c o g b b₀ arr hs hb hB hX hB₀ hX₀ hc ho hg e he
        S r obs obs₂ Rmin hObs hObsS hObsr Q hCharts hSchedule hFresh L A hL hA hL0 tree mark₀ env env₀
        (hMass Q) (hMass₀ Q) hMom hMom₀ hD hD₀ hE hE₀ hV hV₀ hRoot hRoot' hTree hmark hmark₀
        hLaw hLaw₀ hKb hKb₀ (hChoice Q) (hChoice₀ Q) f f₀ C hC hf hf₀ hb' hb₀' ht U V

#print axioms actual_joint_label_mark_window
end MakWindow
