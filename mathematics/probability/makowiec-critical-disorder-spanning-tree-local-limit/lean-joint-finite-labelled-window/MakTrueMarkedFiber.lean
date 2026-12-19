import MakTrueLocalCutFiber
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer

/-- Joint observed-label/mark pattern convergence on a fixed finite
combinatorial fiber of the physical complete/PWIT cost window. This
theorem keeps the classical unmarked-coupling and transfer-current law
interfaces visible, and does not supply any convergence of marked laws,
cutoff kernels or probability errors as inputs. -/
theorem actual_marked_window_fiber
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
    (hObsS : S obs₂=S obs) (hObsr : r obs₂=r obs+r obs) (Q : BondShape)
    (hCharts : ∀ᵐ ω ∂μ,∀ m,∀ᶠ n in atTop,originalUnmarkedPatch c o g arr S r n ω m (e n ω))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (hFresh : ∀ R : ℕ,∀ᵐ ω ∂μ,∀ f,pwCost (g ω) f≠R)
    (L A : ℕ→ℝ) (hL : ∀ R,0≤L R) (hA : ∀ R,0≤A R) (hL0 : Tendsto L atTop (𝓝 0))
    (tree : ∀ n,Ω→SimpleGraph (vertexAt n)) (mark₀ : Ω→PWEdge→Bool)
    (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ}) (env₀ : {m : MeasurableSpace Ω // m≤mΩ}) :
    let X n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
    let Y := pwitEnv g b₀ arr hs hB₀ hX₀ hg
    let F n := finitePhysicalFiber μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
      (e n) (he n) (S obs) (r obs) Rmin hObs Q
    let G := pwitPhysicalFiber μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q
    (∀ n,FiberMassIdentities μ (X n) (F n)) → FiberMassIdentities μ Y G →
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
    (∀ n f,@MeasurableSet Ω (env n).val {ω | (F n).choices ω=f}) →
    (∀ f,@MeasurableSet Ω env₀.val {ω | G.choices ω=f}) →
    ∀ (f : ℕ→Ω→ℝ) (f₀ : Ω→ℝ) (C : ℝ),0≤C →
      (∀ n,@Measurable Ω ℝ (env n).val inferInstance (f n)) →
      @Measurable Ω ℝ env₀.val inferInstance f₀ →
      (∀ n ω, |f n ω|≤C) → (∀ ω,|f₀ ω|≤C) →
      (∀ᵐ ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω))) →
      ∀ (U V : Finset (FiberIndex Q)),
      Tendsto (fun n => ∫ ω,f n ω * oneIf (includes (optionalMark (F n).choices (treeMark (tree n))) U ω ∧
        absent (optionalMark (F n).choices (treeMark (tree n))) V ω) ∂μ) atTop
        (𝓝 (∫ ω,f₀ ω * oneIf (includes (optionalMark G.choices mark₀) U ω ∧
          absent (optionalMark G.choices mark₀) V ω) ∂μ)) := by
  classical
  dsimp only
  intro hMass hMass₀ hMom hMom₀ hD hD₀ hE hE₀ hMTV hMTV₀ hRoot hRoot' hTree hmark hmark₀
    hLaw hLaw₀ hKb hKb₀ hChoice hChoice₀ f f₀ C hC hf hf₀ hbf hbf₀ ht U V
  let X n := finiteEnv n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
  let Y := pwitEnv g b₀ arr hs hB₀ hX₀ hg
  let F n := finitePhysicalFiber μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
      (e n) (he n) (S obs) (r obs) Rmin hObs Q
  let G := pwitPhysicalFiber μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q
  have hCut (k R D : ℕ) : TendstoInMeasure μ (fun n => (F n).cut (εSeq k) R D) atTop
      (G.cut (εSeq k) R D) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun n => (F n).strong_cut_meas (fun f => (env n).property _ (hChoice n f)) R D (εSeq_pos k))
    filter_upwards [hCharts,hFresh R] with ω hP hfr
    exact actual_fiber_cut_limit μ c o g b b₀ arr hs hb hB hX hB₀ hX₀ hc ho hg e he
      S r obs Rmin hObs Q ω hP hSchedule R D hfr (εSeq_pos k)
  have hSize : ∀ δ>(0:ℝ≥0∞),∃ M,μ {ω | M<(G.B₂ ω (Y.o ω)).card}≤δ ∧
       ∀ᶠ n in atTop,μ {ω | M<((F n).B₂ ω ((X n).o ω)).card}≤δ := by
    apply eventual_equal_size_tight μ (fun n ω => ((F n).B₂ ω ((X n).o ω)).card)
      (fun ω => (G.B₂ ω (Y.o ω)).card)
      (fun n => measurable_finset_card_from_membership _ (random_finset_membership_meas _ _ (F n).B₂meas (X n).mO))
      (measurable_finset_card_from_membership _ (random_finset_membership_meas _ _ G.B₂meas Y.mO))
    filter_upwards [hCharts] with ω hω
    filter_upwards [hω obs₂] with n hn
    have hC := CostPatch.matches_card _ _ _ _ (hn.2 obs₂ le_rfl)
    simpa [F,G,X,Y,finitePhysicalFiber,pwitPhysicalFiber,finiteEnv,pwitEnv,actualFinitePatch,
      actualLimitPatch,completeCostPatch,pwitCostPatch,hObsS,hObsr] using hC
  have hEq3 (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n => ∫ ω,rootMass ((X n).N ω) (o n ω) ε ∂μ) atTop
        (𝓝 (∫ ω,rootMass (Y.N ω) [] ε ∂μ)) := by
    have hPrior (m : ℕ) : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,∃ p : finiteRelabel n,
        originalUnmarkedPatch c o g arr S r n ω m p := by
      filter_upwards [hCharts] with ω hω
      exact (hω m).mono fun n hn => ⟨e n ω,hn⟩
    simpa [rootMass,rootDiagonal,real_inner_smul_right,X,Y,finiteEnv,pwitEnv] using
      (actual_eq3_rooted μ c o g b b₀ arr hs hb hB hX hB₀ hX₀ hc ho hg S r hSchedule hFresh hPrior
        hε L A hL hA hL0 hMom hMom₀ hD hD₀ (hMTV ε hε) (hMTV₀ ε hε))
  have hReg : ∀ δ>(0:ℝ≥0∞),∀ᶠ k in atTop,∀ᶠ n in atTop,
      (∫⁻ ω,(F n).regLoss (εSeq k) ω ((X n).o ω) ∂μ)≤δ := by
    refine physical_regularization_two_scale μ Y.N Y.o ?_ ?_
      (fun n ε => ∫ ω,rootMass ((X n).N ω) (o n ω) ε ∂μ) _ hEq3 ?_
    · exact Filter.Eventually.of_forall fun ω => pwit_connected
    · intro ε hε
      have hmeas := Y.measurable_uncut_root hε
      simp only [rootMass,rootDiagonal] at hmeas ⊢
      simpa [real_inner_smul_right] using (measurable_const.mul hmeas).aestronglyMeasurable
    · intro k n
      refine physical_finite_root_projection_budget μ (X n).N (o n) (tree n) (env n).val
        (hTree n) (hmark n) (hLaw n) (X n).mH (X n).mT (X n).mC (εSeq_pos k) (hRoot n k) (hRoot' n k) ?_
      intro e'
      apply (integrable_const (1:ℝ)).mono'
        (measurable_wired_entry (X n).N (X n).mH (X n).mT (X n).mC e' e').aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,←singleton_minor e' (wiredKernel ((X n).N ω))]
        exact hKb n ω {e'}
  have hSmall (k : ℕ) (δ : ℝ≥0∞) (hδ : 0<δ) : ∃ R≥Rmin,∃ D,
      (∫⁻ ω,G.removed R D ω (Y.o ω) ∂μ)≤δ ∧
      (∫⁻ ω,G.tailLoss (εSeq k) R D ω (Y.o ω) ∂μ)≤δ ∧
      ∀ᶠ n in atTop,
        (∫⁻ ω,(F n).removed R D ω ((X n).o ω) ∂μ)≤δ ∧
        (∫⁻ ω,(F n).tailLoss (εSeq k) R D ω ((X n).o ω) ∂μ)≤δ := by
    obtain ⟨z,hz,hzz⟩ : ∃ z : ℝ,0<z ∧ ENNReal.ofReal z≤δ := by
      by_cases h : δ=∞
      · simp [h]; exact ⟨1,by norm_num⟩
      · exact ⟨δ.toReal,ENNReal.toReal_pos hδ.ne' h, (ENNReal.ofReal_toReal h).le⟩
    obtain ⟨R,hR,D,_,hG,hG',hF⟩ := choose_physical_cut_moments
      (fun R D n => ∫⁻ ω,(F n).removed R D ω ((X n).o ω) ∂μ)
      (fun R D => ∫⁻ ω,G.removed R D ω (Y.o ω) ∂μ)
      (fun R D n => ∫⁻ ω,(F n).tailLoss (εSeq k) R D ω ((X n).o ω) ∂μ)
      (fun R D => ∫⁻ ω,G.tailLoss (εSeq k) R D ω (Y.o ω) ∂μ)
      (4/εSeq k) (div_nonneg (by norm_num) (εSeq_pos k).le) L A hL hA hL0
      (fun R D hD' => (hMom R).mono fun n hh =>
        actual_cut_errors_bound (X n) μ R D hD' (εSeq_pos k) (L R) (A R) (hL R) (hA R)
          hh.1 hh.2.1 hh.2.2 (hD R D n) (hE k R D n))
      (fun R D hD' => actual_cut_errors_bound Y μ R D hD' (εSeq_pos k) (L R) (A R) (hL R) (hA R)
        (hMom₀ R).1 (hMom₀ R).2.1 (hMom₀ R).2.2 (hD₀ R D) (hE₀ k R D)) Rmin z hz
    exact ⟨R,hR,D,hG.trans hzz,hG'.trans hzz,hF.mono fun n hn => ⟨hn.1.trans hzz,hn.2.trans hzz⟩⟩
  exact joint_physical_fiber_limit μ X Y F G hMass hMass₀ Rmin (fun _ => le_rfl) le_rfl
    (fun k R D _ => hCut k R D) hSize hReg hSmall (fun n => treeMark (tree n)) mark₀ env env₀
    hChoice hChoice₀ hmark hmark₀ hLaw hLaw₀ hKb hKb₀ f f₀ C hC hf hf₀ hbf hbf₀ ht U V

end MakWindow
