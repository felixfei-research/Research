import MakJointNestedTests
import MakSampledBridgePrior
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
set_option maxHeartbeats 800000

theorem actual_joint_nested_label_mark_windows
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
    (S : ℕ→ℝ) (r : ℕ→ℕ) (obs obs₂ small Rmin : ℕ) (hObs : S obs≤Rmin)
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
    let Sₙ n ω := chartBondPairs (actualFinitePatch c o S r n obs ω) (e n ω)
    let S₀ ω := chartBondPairs (actualLimitPatch g arr S r obs ω) (Function.Embedding.refl _)
    let Lₙ (Q : BondShape) n ω (i : FiberIndex Q) :=
      embeddedPairCost c ω (fun j => e j ω) i.val.1 i.val.2 n
    let L₀ (Q : BondShape) ω (i : FiberIndex Q) := pwCost (g ω) (realPWITBond i.val)
    (∀ n f,@Measurable Ω ℝ (env n).val _ (fun ω => c n ω f)) →
    (∀ n i,@MeasurableSet Ω (env n).val {ω | o n ω=i}) →
    (∀ n,@Measurable Ω (finiteRelabel n) (env n).val ⊤ (e n)) →
    (∀ v k,@Measurable Ω ℝ env₀.val _ (fun ω => g ω v k)) →
    let Pₙ n ω := chartBondPairs (actualFinitePatch c o S r n small ω) (e n ω)
    let P₀ ω := chartBondPairs (actualLimitPatch g arr S r small ω) (Function.Embedding.refl _)
    ∀ (Φ : (Q : BondShape)→BondShape→(FiberIndex Q→ℝ)→(FiberIndex Q→Bool)→ℝ)
      (C : ℝ),0≤C →
      (∀ Q P σ,Continuous (fun x => Φ Q P x σ)) →
      (∀ Q P x σ,|Φ Q P x σ|≤C) →
      Tendsto (fun n => ∫ ω,Φ (Sₙ n ω) (Pₙ n ω) (Lₙ (Sₙ n ω) n ω)
        (fun i => treeMark (tree n) ω (completeFiberEdge (actualFinitePatch c o S r n obs ω)
          (e n ω) (o n ω) i.val)) ∂μ) atTop
        (𝓝 (∫ ω,Φ (S₀ ω) (P₀ ω) (L₀ (S₀ ω) ω)
          (fun i => mark₀ ω (realPWITBond i.val)) ∂μ)) := by
  classical
  dsimp only
  intro hMass hMass₀ hMom hMom₀ hD hD₀ hE hE₀ hV hV₀ hRoot hRoot' hTree hmark hmark₀
    hLaw hLaw₀ hKb hKb₀ hcost hroot hre hgap Φ C hC hΦ hBnd
  let F (Q : BondShape) n := finitePhysicalFiber μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
    (e n) (he n) (S obs) (r obs) Rmin hObs Q
  let G (Q : BondShape) := pwitPhysicalFiber μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q
  let Q n ω := chartBondPairs (actualFinitePatch c o S r n obs ω) (e n ω)
  let Q₀ ω := chartBondPairs (actualLimitPatch g arr S r obs ω) (Function.Embedding.refl _)
  let P n ω := chartBondPairs (actualFinitePatch c o S r n small ω) (e n ω)
  let P₀ ω := chartBondPairs (actualLimitPatch g arr S r small ω) (Function.Embedding.refl _)
  let xn (q : BondShape) n ω (i : FiberIndex q) := embeddedPairCost c ω (fun n => e n ω) i.val.1 i.val.2 n
  let x₀ (q : BondShape) ω (i : FiberIndex q) := pwCost (g ω) (realPWITBond i.val)
  let mn (q : BondShape) n := optionalMark (F q n).choices (treeMark (tree n))
  let m₀ (q : BondShape) := optionalMark (G q).choices mark₀
  have hShape (j n q) : @MeasurableSet Ω (env n).val
      {ω | chartBondPairs (actualFinitePatch c o S r n j ω) (e n ω)=q} := by
    letI : MeasurableSpace Ω := (env n).val
    exact (finite_real_shape_hop n (c n) (o n) (S j) (r j) (hcost n) (e n) (hre n) (hroot n))
      (by trivial : @MeasurableSet BondShape ⊤ {q})
  have hShape₀ (j q) : @MeasurableSet Ω env₀.val
      {ω | chartBondPairs (actualLimitPatch g arr S r j ω) (Function.Embedding.refl _)=q} := by
    letI : MeasurableSpace Ω := env₀.val
    exact (pwit_real_shape_meas g arr (S j) (r j) hgap)
      (by trivial : @MeasurableSet BondShape ⊤ {q})
  have hS : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,Q n ω=Q₀ ω ∧ P n ω=P₀ ω := by
    filter_upwards [hCharts] with ω hω
    exact (exact_chart_shape c o g arr e S r obs ω hω).and (exact_chart_shape c o g arr e S r small ω hω)
  have hXn (q n) : @Measurable Ω (FiberIndex q→ℝ) (env n).val _ (xn q n) := by
    letI : MeasurableSpace Ω := (env n).val
    exact measurable_pi_lambda _ (fun i => embedded_pair_cost_measurable c e n i.val.1 i.val.2 (hcost n) (hre n))
  have hXl (q) : @Measurable Ω (FiberIndex q→ℝ) env₀.val _ (x₀ q) := by
    letI : MeasurableSpace Ω := env₀.val
    exact measurable_pi_lambda _ (fun i => pwCost_measurable g hgap (realPWITBond i.val))
  have hXL (q) : ∀ᵐ ω ∂μ,Q₀ ω=q→Tendsto (fun n => xn q n ω) atTop (𝓝 (x₀ q ω)) := by
    filter_upwards [hCharts] with ω hω hq
    exact exact_chart_labels c o g arr e S r obs ω hω hSchedule q hq
  have hChoice (q n f) : @MeasurableSet Ω (env n).val {ω | (F q n).choices ω=f} := by
    letI : MeasurableSpace Ω := (env n).val
    have hz := primitive_finite_choice_meas (0 : Measure Ω) n (c n) (o n) (b n) (hB n) (hX n)
      (hcost n) (hroot n) (e n) (hre n) (S obs) (r obs) Rmin hObs q f
    convert hz using 1
  have hChoice₀ (q f) : @MeasurableSet Ω env₀.val {ω | (G q).choices ω=f} := by
    letI : MeasurableSpace Ω := env₀.val
    have hz := primitive_pwit_choice_meas (0 : Measure Ω) g b₀ arr hs hB₀ hX₀ hgap (S obs) (r obs) Rmin hObs q f
    convert hz using 1
  have hm (q n i) : Measurable (fun ω => mn q n ω i) :=
    optional_projection_entry_meas (F q n).choices _ (fun f => (env n).property _ (hChoice q n f)) (hmark n) i
  have hm₀ (q i) : Measurable (fun ω => m₀ q ω i) :=
    optional_projection_entry_meas (G q).choices _ (fun f => env₀.property _ (hChoice₀ q f)) hmark₀ i
  have h := joint_nested_windows μ Q P Q₀ P₀ env env₀ (hShape obs) (hShape small)
    (hShape₀ obs) (hShape₀ small) hS xn x₀ hXn hXl hXL mn m₀ hm hm₀ Φ hΦ C hC hBnd (by
      intro q f f₀ hf hf₀ hb' hb₀' ht U V
      exact actual_marked_window_fiber μ c o g b b₀ arr hs hb hB hX hB₀ hX₀ hc ho hg e he
        S r obs obs₂ Rmin hObs hObsS hObsr q hCharts hSchedule hFresh L A hL hA hL0 tree mark₀ env env₀
        (hMass q) (hMass₀ q) hMom hMom₀ hD hD₀ hE hE₀ hV hV₀ hRoot hRoot' hTree hmark hmark₀
        hLaw hLaw₀ hKb hKb₀ (hChoice q) (hChoice₀ q) f f₀ C hC hf hf₀ hb' hb₀' ht U V)
  have hf (n : ℕ) (ω : Ω) :=
    finite_sampled_cut_mark_reads_original μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
      (e n) (he n) (S obs) (r obs) Rmin hObs (treeMark (tree n)) ω
  have hp (ω : Ω) := pwit_sampled_cut_mark_reads_original μ g b₀ arr hs hB₀ hX₀ hg
      (S obs) (r obs) Rmin hObs mark₀ ω
  dsimp only [Q,Q₀,P,P₀,xn,x₀,mn,m₀,F,G] at h
  simp only [actualFinitePatch,actualLimitPatch] at h ⊢
  simpa only [hf,hp] using h

#print axioms actual_joint_nested_label_mark_windows
end MakWindow
