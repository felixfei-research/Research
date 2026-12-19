import MakSampledModelMeas
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def finiteSampledWindow (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (o : ∀ n,Ω→vertexAt n) (e : ∀ n,Ω→finiteRelabel n) (r S n : ℕ) (ω : Ω) : BondShape :=
  chartBondPairs (completeCostPatch (c n ω) S r (o n ω)) (e n ω)

noncomputable def pwitSampledWindow (g : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (r S : ℕ) (ω : Ω) : BondShape :=
  chartBondPairs (pwitCostPatch (g ω) (arr ω) S r []) (Function.Embedding.refl _)

noncomputable def finiteWindowMark (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (o : ∀ n,Ω→vertexAt n) (T : ∀ n,Ω→SimpleGraph (vertexAt n)) (e : ∀ n,Ω→finiteRelabel n)
    (q : BondShape) (r S n : ℕ) (ω : Ω) (i : FiberIndex q) : Bool :=
  treeMark (T n) ω (completeFiberEdge (completeCostPatch (c n ω) S r (o n ω)) (e n ω) (o n ω) i.val)

noncomputable def pwitWindowMark (m : Ω→PWEdge→Bool)
    (q : BondShape) (ω : Ω) (i : FiberIndex q) : Bool := m ω (realPWITBond i.val)

set_option maxHeartbeats 700000

/-- Final probability assembly for the literal original finite complete
Gibbs graph and rate-one PWIT weighted forest, in the common rooted chart.
Independent inputs are the already separately proved finite-window/trace
interfaces, ordinary rooted moments/marked mass transport, and primitive
measure facts. No sampled-ball convergence, forest degree bound, marked
window tightness, or cutoff-error guarantee is among the hypotheses. -/
theorem actual_sampled_ball_limit
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ)
    (T : ∀ n,Ω→SimpleGraph (vertexAt n)) (e : ∀ n,Ω→finiteRelabel n)
    (he : ∀ n ω,e n ω (o n ω)=[])
    (g : Ω→PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (m : Ω→PWEdge→Bool) (hg : ∀ v k,Measurable (fun ω => g ω v k)) :
    let X := finiteSampledView c o b T e he
    let Y := pwitSampledView g b₀ hs m
    let A := finiteSampledCutChart c o b T e he
    let B := pwitSampledCutChart g b₀ hs arr m
    let A₁ n j (S : ℕ) ω v := walkBall (completeCutGraph (c n ω) S) j v
    let B₁ j (S : ℕ) ω v := actualWindowBall (pwCostGraph (g ω) S) (pwCostGraph_localfinite _ _ (arr ω)) j v
    (∀ n,SampledPrimitiveMeas (X n)) → SampledPrimitiveMeas Y →
    (∀ r S n,Measurable (finiteSampledWindow c o e r S n)) →
    (∀ r S,Measurable (pwitSampledWindow g arr r S)) →
    (∀ r S n q i,Measurable (fun ω => finiteWindowMark c o T e q r S n ω i)) →
    (∀ q i,Measurable (fun ω => pwitWindowMark m q ω i)) →
    (∀ n,∀ᵐ ω ∂μ,(T n ω).IsTree) →
    (∀ n,(∫⁻ ω,(treeDegree (T n) ω (o n ω):ℝ≥0∞) ∂μ)
      = ∫⁻ ω,uniformRootAverage (fun v => (treeDegree (T n) ω v:ℝ≥0∞)) ∂μ) →
    physicalJointWindowLimits μ X Y A B →
    (∀ (n j a : ℕ),MarkedWindowTransport μ (X n).o (A₁ n j a) (A₁ n (j+j) a) (X n).rootBad) →
    (∀ (j a : ℕ),MarkedWindowTransport μ Y.o (B₁ j a) (B₁ (j+j) a) Y.rootBad) →
    (∀ j a δ,0<δ → ∃ M, μ {ω | M<(B₁ (j+j) a ω (Y.o ω)).card}≤δ ∧
      ∀ᶠ n in atTop,μ {ω | M<(A₁ n (j+j) a ω ((X n).o ω)).card}≤δ) →
    ∀ (loss : ℕ→ℕ→ℝ≥0∞) (long : ℕ→ℝ≥0∞),
    (∀ δ>0,∀ᶠ k in atTop,∀ᶠ n in atTop,loss k n≤δ) → Tendsto long atTop (𝓝 0) →
    (∀ (k R : ℕ),∀ᶠ n in atTop,(∫⁻ ω,sampledLongCount (X n).N
      (fun ω f => (R:ℝ)<(X n).label ω f) (X n).marks (X n).o ω ∂μ)≤
      loss k n+ENNReal.ofReal (2/εSeq k)*long R) →
    ∀ (r : ℕ) (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) (C : ℝ),0≤C →
      (∀ q,Continuous (Ψ q)) → (∀ q y,|Ψ q y|≤C) →
      Tendsto (fun n => ∫ ω,(X n).test r Ψ ω ∂μ) atTop (𝓝 (∫ ω,Y.test r Ψ ω ∂μ)) := by
  classical
  dsimp only
  intro hX hY hQ hQ₀ hMarks hMarks₀ hTree hRoot hJoint hM hM₀ hSize loss long hLost hLong hBound
    r Ψ C hC hΨ hΨB
  let X := finiteSampledView c o b T e he
  let Y := pwitSampledView g b₀ hs m
  let A := finiteSampledCutChart c o b T e he
  let B := pwitSampledCutChart g b₀ hs arr m
  let A₁ n j (S : ℕ) ω v := walkBall (completeCutGraph (c n ω) S) j v
  let B₁ j (S : ℕ) ω v := actualWindowBall (pwCostGraph (g ω) S) (pwCostGraph_localfinite _ _ (arr ω)) j v
  have hClip (S M : ℕ) : (∫⁻ ω,min (M:ℝ≥0∞) (chartMarkedRootTest
      (pwitSampledWindow g arr 1 S ω) (pwitWindowMark m _ ω) []:ℝ≥0∞) ∂μ)≤2 := by
    let Q n := finiteSampledWindow c o e 1 S n
    let Q₀ := pwitSampledWindow g arr 1 S
    let M₁ (q : BondShape) n := finiteWindowMark c o T e q 1 S n
    let M₀ (q : BondShape) := pwitWindowMark m q
    have hD (n) : Measurable (fun ω => chartMarkedRootTest (Q n ω) (M₁ (Q n ω) n ω) []) :=
      chart_count_measurable (Q n) (hQ 1 S n) (fun q => M₁ q n) (fun q => hMarks 1 S n q)
    have hd : Measurable (fun ω => chartMarkedRootTest (Q₀ ω) (M₀ (Q₀ ω) ω) []) :=
      chart_count_measurable Q₀ (hQ₀ 1 S) M₀ hMarks₀
    have hBd (n) : (∫⁻ ω,(chartMarkedRootTest (Q n ω) (M₁ (Q n ω) n ω) []:ℝ≥0∞) ∂μ)≤2 :=
      finite_chart_root_degree_expect μ (c n) (o n) (e n) (T n) (b n) S 1 le_rfl (he n) (hTree n) (hRoot n)
    refine RootWindow.root_count_test_from_joint μ Q Q₀ (fun n ω => M₁ (Q n ω) n ω)
      (fun ω => M₀ (Q₀ ω) ω)
      (fun n ω i => (X n).pairCost ω i.val) (fun ω i => Y.pairCost ω i.val) ?_ hD hd hBd M
    exact hJoint 1 S
  have hInf : Tendsto (fun S => μ {ω | Y.rootBad S ω (Y.o ω)}) atTop (𝓝 0) := by
    simpa only [SampledNetworkView.rootBad,Y,pwitSampledView,pwNetwork,and_assoc] using
      (actual_pwit_degree_and_tail μ g b₀ arr hs m hY.mark hg 1 le_rfl hClip).2
  have hFin := finite_long_marked_root_tight
    (fun n R => ∫⁻ ω,sampledLongCount (X n).N
      (fun ω f => (R:ℝ)<(X n).label ω f) (X n).marks (X n).o ω ∂μ)
    loss long (fun k => ENNReal.ofReal (2/εSeq k)) hLost hLong
    (fun _ => ENNReal.ofReal_ne_top) hBound
  have hBad (δ : ℝ≥0∞) (hδ : 0<δ) :
      ∀ᶠ S in atTop,∀ᶠ n in atTop,μ {ω | (X n).rootBad S ω ((X n).o ω)}≤δ := by
    filter_upwards [hFin δ hδ] with S hS
    filter_upwards [hS] with n hn
    exact (finite_root_bad_count μ (X n) S ((hM n 0 0).badMeas S)).trans hn
  have hStep := sampled_model_one_step μ X Y A₁ (fun n j a => A₁ n (j+j) a)
    B₁ (fun j a => B₁ (j+j) a)
    (fun n j a ω v => (complete_cost_near_walkBall (c n ω) (b n) a (o n ω) v j).symm)
    (fun j a ω v => (pwit_cost_near_windowBall (g ω) b₀ a (hs ω) (arr ω) [] v j).symm)
    hM hM₀ hSize hBad hInf
  exact full_sampled_ball_tests μ X Y r (A r) (B r)
    (fun n => (hX n).bad_meas) hY.bad_meas hStep Ψ C hC hΨB
    (fun n => (hX n).full_test_meas r Ψ hΨ) (hY.full_test_meas r Ψ hΨ)
    (fun S n => measurable_sampled_cut_test (X n) r S (A r S n) (hQ r S n)
      (fun q ω i => finiteWindowMark c o T e q r S n ω i) (hMarks r S n)
      (fun _ => rfl) (hX n).pairCost Ψ hΨ)
    (fun S => measurable_sampled_cut_test Y r S (B r S) (hQ₀ r S) (pwitWindowMark m) hMarks₀
      (fun _ => rfl) hY.pairCost Ψ hΨ)
    (fun S => sampled_cut_test_of_physical_joint μ X Y A B hJoint r S Ψ C hC hΨ hΨB)

#print axioms actual_sampled_ball_limit
end MakWindow
