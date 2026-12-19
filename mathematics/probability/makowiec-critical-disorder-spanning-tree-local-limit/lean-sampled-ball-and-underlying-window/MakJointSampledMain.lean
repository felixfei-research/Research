import MakPhysicalJointFull
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
set_option maxHeartbeats 800000

theorem actual_joint_sampled_ball_from_eq3
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ)
    (T : ∀ n,Ω→SimpleGraph (vertexAt n)) (e : ∀ n,Ω→finiteRelabel n)
    (he : ∀ n ω,e n ω (o n ω)=[])
    (g : Ω→PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (m : Ω→PWEdge→Bool) (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (a : ℝ) (h r a' : ℕ) (ha : a≤a')
    (hB : ∀ n,0≤b n) (hX : ∀ n ω f,0≤c n ω f) (hB₀ : 0≤b₀) (hX₀ : ∀ ω f,0≤pwCost (g ω) f)
    (hc : ∀ n f,Measurable (fun ω => c n ω f)) (ho : ∀ n v,MeasurableSet {ω | o n ω=v})
    (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ})
    (hcost : ∀ n f,@Measurable Ω ℝ (env n).val _ (fun ω => c n ω f))
    (hroot : ∀ n v,@MeasurableSet Ω (env n).val {ω | o n ω=v}) :
    let W n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
    let W₀ := pwitEnv g b₀ arr hs hB₀ hX₀ hg
    let X := finiteSampledView c o b T e he
    let Y := pwitSampledView g b₀ hs m
    let A := finiteSampledCutChart c o b T e he
    let B := pwitSampledCutChart g b₀ hs arr m
    let A₁ n j (S : ℕ) ω v := walkBall (completeCutGraph (c n ω) S) j v
    let B₁ j (S : ℕ) ω v := actualWindowBall (pwCostGraph (g ω) S) (pwCostGraph_localfinite _ _ (arr ω)) j v
    let P n := finiteUnderlying c o e a h n
    let P₀ := pwitUnderlying g arr a h
    let Q S n := finiteSampledWindow c o e (max r h) S n
    let Q₀ S := pwitSampledWindow g arr (max r h) S
    let mₛ n ω := finiteUnderlyingMark c o e T a h n ω
    let mₛ₀ ω := pwitWindowMark m (P₀ ω) ω
    let mₙ q S n := finiteWindowMark c o T e q (max r h) S n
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
    (∀ n,HasConditionalTransfer μ (treeMark (T n)) (fun ω => wiredKernel ((W n).N ω)) (env n).val) →
    (∀ n k,(∫⁻ ω,incidentProjectionLoss ((W n).N ω) (εSeq k) (o n ω) ∂μ) =
      ∫⁻ ω,uniformRootAverage (incidentProjectionLoss ((W n).N ω) (εSeq k)) ∂μ) →
    (∀ n k,(∫ ω,(∑ i : vertexAt n,rootMass ((W n).N ω) i (εSeq k))/(Fintype.card (vertexAt n):ℝ) ∂μ) =
      ∫ ω,rootMass ((W n).N ω) (o n ω) (εSeq k) ∂μ) →
    (∀ ε>0,Tendsto (fun n => ∫ ω,rootMass ((W n).N ω) (o n ω) ε ∂μ) atTop
      (𝓝 (∫ ω,rootMass (W₀.N ω) [] ε ∂μ))) →
    ∀ (L : ℕ→ℝ), Tendsto L atTop (𝓝 0) →
    (∀ R,∀ᶠ n in atTop,(∫⁻ ω,(W n).longCost R ω ∂μ)≤ENNReal.ofReal (L R)) →
    (∀ n,Measurable (P n)) → Measurable P₀ →
    (∀ S n,Measurable (Q S n)) → (∀ S,Measurable (Q₀ S)) →
    (∀ n q i,Measurable (fun ω => treeMark (T n) ω
      (completeFiberEdge (completeCostPatch (c n ω) a h (o n ω)) (e n ω) (o n ω) (i : FiberIndex q).val))) →
    (∀ q S n i,Measurable (fun ω => mₙ q S n ω i)) →
    (∀ S≥a',∀
      (Φ : (q : BondShape)→BondShape→(FiberIndex q→ℝ)→(FiberIndex q→Bool)→ℝ) C,
      0≤C → (∀ q p σ,Continuous (fun y => Φ q p y σ)) → (∀ q p y σ,|Φ q p y σ|≤C) →
      Tendsto (fun n => ∫ ω,Φ (Q S n ω) (P n ω) (fun i => (X n).pairCost ω i.val) (mₙ (Q S n ω) S n ω) ∂μ)
        atTop (𝓝 (∫ ω,Φ (Q₀ S ω) (P₀ ω) (fun i => Y.pairCost ω i.val)
          (pwitWindowMark m (Q₀ S ω) ω) ∂μ))) →
    ∀ (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
      (C : ℝ),0≤C → (∀ U P σ,Continuous (fun z : (FiberIndex U→ℝ)×(FiberIndex P→ℝ) => Ψ U P z.1 z.2 σ)) →
      (∀ U P x y σ,|Ψ U P x y σ|≤C) →
      Tendsto (fun n => ∫ ω,Ψ ((X n).shape r ω) (P n ω) (fun i => (X n).pairCost ω i.val)
        (fun i => (X n).pairCost ω i.val) (mₛ n ω) ∂μ) atTop
        (𝓝 (∫ ω,Ψ (Y.shape r ω) (P₀ ω) (fun i => Y.pairCost ω i.val)
          (fun i => Y.pairCost ω i.val) (mₛ₀ ω) ∂μ)) := by
  classical
  dsimp only
  intro hMe hMe₀ hQ hQ₀ hMarks hMarks₀ hTree hRootDegree hJoint hM hM₀ hSize
    hLaw hRoot hRoot' hEq3 L hLong hMom
    hP hP₀ hQbig hQ₀big hSmall hLarge hNested Ψ C hC hΨ hΨB
  let W n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
  let F n := finiteSampledView c o b T e he n
  let loss k n := ∫⁻ ω,incidentProjectionLoss ((W n).N ω) (εSeq k) (o n ω) ∂μ
  have hm (n f) : Measurable (fun ω => treeMark (T n) ω f) := (hMe n).mark f
  have hReg := finite_projection_loss_from_actual_eq3 μ c o b g b₀ arr hs hB hX hB₀ hX₀ hc ho hg T env
    hTree hm hLaw hRoot hRoot' hEq3
  have hT := finite_long_tail_from_trace μ c o b T e he hB hX hc ho env hcost hroot hm hLaw
  have hBound (k R : ℕ) : ∀ᶠ n in atTop,
      (∫⁻ ω,sampledLongCount (F n).N (fun ω f => (R:ℝ)<(F n).label ω f)
        (F n).marks (F n).o ω ∂μ)≤loss k n+ENNReal.ofReal (2/εSeq k)*ENNReal.ofReal (L R) := by
    filter_upwards [hMom R] with n hn
    exact (hT k R n).trans (add_le_add_left (mul_le_mul_left' hn _) _)
  have hStep := actual_marked_one_step_from_window_and_trace μ c o b T e he g b₀ hs arr m hg
    hMe hMe₀ hQ hQ₀ hMarks hMarks₀ hTree hRootDegree hJoint hM hM₀ hSize
    loss (fun R => ENNReal.ofReal (L R)) hReg (by simpa using ENNReal.tendsto_ofReal hLong) hBound
  exact actual_full_sampled_ball_and_window μ c o b T e he g b₀ hs arr m a h r a' ha
    hMe hMe₀ hP hP₀ hQbig hQ₀big hSmall hLarge hStep hNested Ψ C hC hΨ hΨB

#print axioms actual_joint_sampled_ball_from_eq3
#print axioms actual_joint_nested_label_mark_windows
#print axioms actual_full_sampled_ball_and_window
end MakWindow
