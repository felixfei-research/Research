import MakActualSampledModels
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem wired_diagonal_unit (V E : Type*) [DecidableEq V] [DecidableEq E] (N : Network V E) (f : E) :
    0≤wiredKernel N f f ∧ wiredKernel N f f≤1 := by
  have ht : Tendsto (fun k => regularizedKernel N (εSeq k) f f) atTop (𝓝 (wiredKernel N f f)) :=
    ((((vertexEval E f).continuous.continuousAt).tendsto.comp
      (wired_transfer_strong_limit N (vertexDelta f))).comp εSeq_tendsto)
  have hc (k) := regularized_contraction N (εSeq_pos k) (vertexDelta f)
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ht ?_,le_of_tendsto ht ?_⟩
  · intro k
    simpa only [edge_basis_pairing] using (hc k).1
  · exact Eventually.of_forall fun k => by
      have h := real_inner_le_norm (vertexDelta f) (regularized N (εSeq k) (vertexDelta f))
      rw [delta_norm,one_mul] at h
      have hu := (hc k).2
      rw [delta_norm] at hu
      simpa only [edge_basis_pairing] using h.trans hu

theorem finite_long_tail_from_trace
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ)
    (T : ∀ n,Ω→SimpleGraph (vertexAt n)) (e : ∀ n,Ω→finiteRelabel n)
    (he : ∀ n ω,e n ω (o n ω)=[])
    (hB : ∀ n,0≤b n) (hX : ∀ n ω f,0≤c n ω f)
    (hc : ∀ n f,Measurable (fun ω => c n ω f)) (ho : ∀ n v,MeasurableSet {ω | o n ω=v})
    (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ})
    (hcost : ∀ n f,@Measurable Ω ℝ (env n).val _ (fun ω => c n ω f))
    (hroot : ∀ n v,@MeasurableSet Ω (env n).val {ω | o n ω=v})
    (hm : ∀ n f,Measurable (fun ω => treeMark (T n) ω f)) :
    let X := finiteSampledView c o b T e he
    let W n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
    (∀ n,HasConditionalTransfer μ (treeMark (T n)) (fun ω => wiredKernel ((W n).N ω)) (env n).val) →
    ∀ (k R n : ℕ),(∫⁻ ω,sampledLongCount (X n).N
      (fun ω f => (R:ℝ)<(X n).label ω f) (X n).marks (X n).o ω ∂μ)≤
      (∫⁻ ω,incidentProjectionLoss ((W n).N ω) (εSeq k) (o n ω) ∂μ) +
        ENNReal.ofReal (2/εSeq k)*∫⁻ ω,(W n).longCost R ω ∂μ := by
  classical
  dsimp only
  intro hT k R n
  let W := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
  let p ω f := (R:ℝ)<c n ω f ∧ (W.N ω).head f≠(W.N ω).tail f
  have hP (f) : @MeasurableSet Ω (env n).val {ω | p ω f ∧ ((W.N ω).head f=o n ω ∨ (W.N ω).tail f=o n ω)} := by
    letI : MeasurableSpace Ω := (env n).val
    have hC : @MeasurableSet Ω (env n).val {ω | (R:ℝ)<c n ω f} :=
      hcost n f (measurableSet_Ioi (a:=(R:ℝ)))
    have hL : @MeasurableSet Ω (env n).val {ω : Ω | f.out.1≠f.out.2} := MeasurableSet.const _
    have hh : @MeasurableSet Ω (env n).val {ω | f.out.1=o n ω} := by
      simpa only [eq_comm] using hroot n f.out.1
    have ht : @MeasurableSet Ω (env n).val {ω | f.out.2=o n ω} := by
      simpa only [eq_comm] using hroot n f.out.2
    exact (hC.inter hL).inter (hh.union ht)
  have hEq (ω : Ω) : sampledLongCount W.N (fun ω f => (R:ℝ)<c n ω f) (treeMark (T n)) (o n) ω =
      sampledLongCount W.N p (treeMark (T n)) (o n) ω := by
    unfold sampledLongCount
    apply tsum_congr
    intro f
    by_cases hz : (W.N ω).head f=(W.N ω).tail f
    · have hdiag : f=s(f.out.1,f.out.1) := by
        have hz' : f.out.1=f.out.2 := hz
        calc
          f = s(f.out.1,f.out.2) := f.out_eq.symm
          _ = _ := by rw [←hz']
      have hh : treeMark (T n) ω f=false := by rw [hdiag]; simp [treeMark]
      simp [hh]
    · simp [p,hz]
  have hCost (ω : Ω) : incidentCost (W.N ω) (p ω) (o n ω)=W.longCost R ω := by
    unfold incidentCost CutEnv.longCost
    apply tsum_congr
    intro f
    have he : p ω f ↔ ¬W.lo R ω f ∧ (W.N ω).head f≠(W.N ω).tail f := by
      change ((R:ℝ)<c n ω f ∧ f.out.1≠f.out.2) ↔ ¬(f.out.1≠f.out.2 ∧ c n ω f≤R) ∧ f.out.1≠f.out.2
      rw [←not_le]
      tauto
    by_cases hh : p ω f ∧ ((W.N ω).head f=o n ω ∨ (W.N ω).tail f=o n ω)
    · rw [if_pos hh,if_pos ⟨he.mp hh.1,hh.2⟩]
    · rw [if_neg hh,if_neg (fun h => hh ⟨he.mpr h.1,h.2⟩)]
  have ht := sampled_long_edge_bound μ W.N p (treeMark (T n)) (o n) (env n)
    hP (hm n) (fun f => measurable_wired_entry W.N W.mH W.mT W.mC f f)
    (fun ω f => (wired_diagonal_unit _ _ (W.N ω) f).1) (fun ω f => (wired_diagonal_unit _ _ (W.N ω) f).2)
    (hT n) (εSeq_pos k) (projection_incident_meas W.N (o n) (ho n) W.mH W.mT W.mC (εSeq_pos k))
    (incident_cost_measurable W.N p (o n)
      (fun f => (measurableSet_lt measurable_const (hc n f)).inter
        (MeasurableSet.const (f.out.1≠f.out.2))) W.mH W.mT (ho n) W.mC)
  change (∫⁻ ω,sampledLongCount W.N (fun ω f => (R:ℝ)<c n ω f) (treeMark (T n)) (o n) ω ∂μ) ≤ _
  simp only [hEq]
  simpa only [hCost] using ht


/-- Apply the checked regularized trace to the actual tree's mean incident
projection loss, then take the two scales in the original order. -/
theorem finite_projection_loss_from_actual_eq3
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ)
    (g : Ω→PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (hB : ∀ n,0≤b n) (hX : ∀ n ω f,0≤c n ω f)
    (hB₀ : 0≤b₀) (hX₀ : ∀ ω f,0≤pwCost (g ω) f)
    (hc : ∀ n f,Measurable (fun ω => c n ω f)) (ho : ∀ n v,MeasurableSet {ω | o n ω=v})
    (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (T : ∀ n,Ω→SimpleGraph (vertexAt n)) (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ})
    (hTree : ∀ n,∀ᵐ ω ∂μ,(T n ω).IsTree)
    (hm : ∀ n f,Measurable (fun ω => treeMark (T n) ω f)) :
    let X n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
    let Y := pwitEnv g b₀ arr hs hB₀ hX₀ hg
    (∀ n,HasConditionalTransfer μ (treeMark (T n)) (fun ω => wiredKernel ((X n).N ω)) (env n).val) →
    (∀ n k,(∫⁻ ω,incidentProjectionLoss ((X n).N ω) (εSeq k) (o n ω) ∂μ) =
      ∫⁻ ω,uniformRootAverage (incidentProjectionLoss ((X n).N ω) (εSeq k)) ∂μ) →
    (∀ n k,(∫ ω,(∑ i : vertexAt n,rootMass ((X n).N ω) i (εSeq k))/(Fintype.card (vertexAt n):ℝ) ∂μ) =
      ∫ ω,rootMass ((X n).N ω) (o n ω) (εSeq k) ∂μ) →
    (∀ ε>0,Tendsto (fun n => ∫ ω,rootMass ((X n).N ω) (o n ω) ε ∂μ) atTop
      (𝓝 (∫ ω,rootMass (Y.N ω) [] ε ∂μ))) →
    ∀ δ>0,∀ᶠ k in atTop,∀ᶠ n in atTop,
      (∫⁻ ω,incidentProjectionLoss ((X n).N ω) (εSeq k) (o n ω) ∂μ)≤δ := by
  classical
  dsimp only
  intro hLaw hRoot hRoot' hEq3
  let X n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
  let Y := pwitEnv g b₀ arr hs hB₀ hX₀ hg
  refine physical_regularization_two_scale μ Y.N Y.o ?_ ?_
    (fun n ε => ∫ ω,rootMass ((X n).N ω) (o n ω) ε ∂μ) _ hEq3 ?_
  · exact Eventually.of_forall fun ω => pwit_connected
  · intro ε hε
    have hmeas := Y.measurable_uncut_root hε
    simp only [rootMass,rootDiagonal] at hmeas ⊢
    simpa [real_inner_smul_right] using (measurable_const.mul hmeas).aestronglyMeasurable
  · intro k n
    refine physical_finite_root_projection_budget μ (X n).N (o n) (T n) (env n).val
      (hTree n) (hm n) (hLaw n) (X n).mH (X n).mT (X n).mC (εSeq_pos k) (hRoot n k) (hRoot' n k) ?_
    intro f
    apply (integrable_const (1:ℝ)).mono'
      (measurable_wired_entry (X n).N (X n).mH (X n).mT (X n).mC f f).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      obtain ⟨hn,hb⟩ := wired_diagonal_unit _ _ ((X n).N ω) f
      simpa [Real.norm_eq_abs,abs_of_nonneg hn] using hb

end MakWindow
