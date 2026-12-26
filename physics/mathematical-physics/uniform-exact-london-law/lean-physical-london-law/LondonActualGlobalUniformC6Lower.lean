import LondonActualGlobalAssignmentRebase
import LondonActualCanonicalDefectBlob
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 60000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Full fermionic London lower on the genuine finite Coulomb
Hamiltonian, including all spatial and spin coordinates and all IMS
assignments. The separation is uniform over finite particle count,
geometry and normalized wave, and the error is relative to the actual
pair weight, not an extensive particle-count error. No occupation,
local-energy, charge-field, spectral-gap or artificial cutoff
hypothesis is supplied. The domain here is the actual compact C¹
fermionic core. -/
theorem actual_london_global_uniform_C6_lower
    (hDim:Module.finrank ℝ E=3)(hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1){τ:ℝ}(hτ:0<τ):
    ∃R₀:ℝ,1<R₀∧∀(S:Type v)[Fintype S][DecidableEq S],
    ∀(y:S→E)(R:ℝ),R₀≤R→(∀i:S,∃j:S,j≠i)→
    (∀i j:S,i≠j→R≤dist (y i) (y j))→
    ∀Ψ:(S→E)→(S→Fin 2)→ℂ,
    (∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
    (∀i j:S,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -Ψ q σ)→
    let m:=londonSpinfulMass μ Ψ
    let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
    let W6:=londonWeight (fun i j=>dist (y i) (y j));
    -(C6+τ)*W6*m≤londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) Ψ+(Fintype.card S:ℝ)/2*m:=by
  obtain ⟨p⟩:=actual_london_canonical_defect_blob (E:=E) μ
  let δ:=τ/3
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨R₀,d₀,hR₀,hd₀,hScale,hGrouped⟩:=actual_london_grouped_uniform_lower μ hDim hVolume b e₀ he₀ p hδ
  refine ⟨R₀,hR₀,?_⟩
  intro S _ _ y R hR hOther hSep Ψ hΨ hΨS hAnti m C6 W6
  have hC:0≤C6:=by
    change 0≤londonC6FormCoefficient μ hDim e₀ he₀ (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b))
    rw [(actual_london_c6_weak_inverse μ hDim e₀ he₀ (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b))).2];positivity
  let s:=londonNearestDist y
  have hRpos:0<R:=(zero_lt_one.trans hR₀).trans_le hR
  have hNearest(i:S):=actual_london_nearest_distance y hOther hRpos hSep i
  have hs(i:S):R₀≤s i:=hR.trans (hNearest i).1
  have hNear(i j:S)(h:i≠j):s i≤dist (y i) (y j):=(hNearest i).2.1 j h.symm
  have hAtt(i:S):∃j:S,j≠i∧s i=dist (y i) (y j):=(hNearest i).2.2
  let ell:=fun i:S=>24*Real.log (s i)
  have hEll(i:S):0<ell i:=(hScale _ (hs i)).1
  have hSepEll(i j:S)(h:i≠j):ell i+ell j≤dist (y i) (y j):=by
    have h1:=((hScale _ (hs i)).2.1).trans (hNear i j h)
    have h2:=((hScale _ (hs j)).2.1).trans (hNear j i h.symm)
    rw [dist_comm] at h2
    linarith only [h1,h2]
  let χ:=londonGlobalIMS y ell
  let V:=londonLiteralShell b χ
  have hCut:=actual_london_global_logcell_cutoffs y ell hEll hSepEll
  have hShellCont:Continuous V:=london_literal_shell_continuous b χ hCut.1
  have hShellBound:∀x:E,0≤V x∧V x≤d₀:=
    (actual_london_global_shell_bound b y ell hEll hSepEll d₀ hd₀.le (fun i=>(hScale _ (hs i)).2.2)).2
  have hW:0≤W6:=actual_london_weight_nonnegative _
  have hSumWeight:(∑i:S,(s i^6)⁻¹)≤2*W6:=actual_london_nearest_weight_le y s hAtt
  have Hassign(home:S→Option S):
      -(C6+τ)*W6*londonSpinfulMass μ (londonSpinfulLocalized χ home Ψ)≤
      londonSpinfulLiteralEnergy μ b (londonLiteralCorrectedPotential b χ y) (londonSpinfulLocalized χ home Ψ)+
      (Fintype.card S:ℝ)/2*londonSpinfulMass μ (londonSpinfulLocalized χ home Ψ):=by
    let N:=LondonNeutralNuclei home
    let P:=LondonIonicNuclei home
    let T:=LondonDefectElectrons home
    let f:=londonNeutralAssignmentEquiv home
    let a:=londonAssignmentOrigin y home
    let φ:=londonSpinfulLocalized χ home Ψ
    let ψ:=londonRebasedWave f a φ
    let yN:=fun i:N=>y i.1
    let yP:=fun i:P=>y i.1
    let sN:=fun i:N=>s i.1
    let sP:=fun i:P=>s i.1
    let U:N→E→ℝ:=fun i:N=>londonIMSLocalShell (ell i.1)
    let W:P→E→ℝ:=fun i:P=>londonIMSLocalShell (ell i.1)
    let eN:=fun i:N=>londonNeutralDirichletInf μ (U i) (ell i.1)
    let eP:=fun i:P=>londonNeutralDirichletInf μ (W i) (ell i.1)
    let m0:=londonSpinfulMass μ ψ
    let W0:=londonWeight (fun i j:N=>dist (yN i) (yN j))
    let E0:=londonSpinfulLiteralEnergy μ b (fun q=>londonLiteralCoulombPotential (londonGroupedNuclei yN yP)
      (londonGroupedElectrons yN yP (londonSpectatorHome home) q)-londonGroupedShellDensity (londonSpectatorHome home) U W V q) ψ
    have hCrossNe(i:N)(j:P):i.1≠j.1:=by intro H;exact j.2 (H ▸ i.2)
    have hg:=hGrouped N P T yN yP sN sP (fun i=>hs i.1) (fun i=>hs i.1)
      (fun i j h=>hNear i.1 j.1 (fun H=>h (Subtype.ext H))) (fun i j h=>hNear i.1 j.1 (fun H=>h (Subtype.ext H)))
      (fun i j=>hNear i.1 j.1 (hCrossNe i j)) (fun i j=>by rw [dist_comm];exact hNear j.1 i.1 (hCrossNe i j).symm)
    obtain ⟨hEN,hEP,hLo⟩:=hg
    have hCards:=actual_london_assignment_group_card home
    have hCore:=actual_london_localized_compact_core χ home Ψ hCut.1 hΨ hΨS
    have hCoreR:=actual_london_rebased_compact_core f a φ hCore.1 hCore.2
    have hA(j k:T)(hjk:j≠k)(hh:londonSpectatorHome home j=londonSpectatorHome home k):
        ∀q σ,ψ (fun i=>q (Equiv.swap (Sum.inr j) (Sum.inr k) i)) (fun i=>σ (Equiv.swap (Sum.inr j) (Sum.inr k) i))= -ψ q σ:=by
      have H:home (f (Sum.inr j))=home (f (Sum.inr k)):=by
        rw [london_assignment_spectator_original_home home j,london_assignment_spectator_original_home home k,hh]
      exact actual_london_rebased_localized_swap f a χ home Ψ hAnti (Sum.inr j) (Sum.inr k) (fun h=>hjk (Sum.inr.inj h)) H (london_assignment_origin_samehome y home _ _ H)
    have hGeom(q:N⊕T→E)(σ:N⊕T→Fin 2)(h:ψ q σ≠0):=
      actual_london_rebased_assignment_geometry b y ell hEll hSepEll home f Ψ q σ h
    have hLN(q:N⊕T→E)(σ:N⊕T→Fin 2)(h:ψ q σ≠0)(i:N):‖q (Sum.inl i)‖<3*ell i.1/4:=
      ((hGeom q σ h).1 _ i.1 ((actual_london_neutral_assignment_equiv home).1 i)).1
    have hLI(q:N⊕T→E)(σ:N⊕T→Fin 2)(h:ψ q σ≠0)(j:T)(i:P)(hj:londonSpectatorHome home j=some i):‖q (Sum.inr j)‖≤ell i.1:=by
      have H:=london_assignment_spectator_original_home home j;rw [hj] at H
      have HH:=((hGeom q σ h).1 (Sum.inr j) i.1 H).1
      linarith only [HH,hEll i.1]
    have hOut(q:N⊕T→E)(σ:N⊕T→Fin 2)(h:ψ q σ≠0)(j:T)(hj:londonSpectatorHome home j=none)(i:S):
        ell i/2≤dist (y i) (q (Sum.inr j)):=by
      have H:=london_assignment_spectator_original_home home j;rw [hj] at H
      have HH:=((hGeom q σ h).2 (Sum.inr j) H i).le
      rwa [dist_comm,dist_eq_norm]
    -- Direct grouped lower on the same physical wave.
    have Lo:=hLo (londonSpectatorHome home) hCards.2 hCards.1 ψ hCoreR.1 hCoreR.2 hA hLN hLI
      (fun q σ h j hj i=>hOut q σ h j hj i.1) (fun q σ h j hj i=>hOut q σ h j hj i.1) V hShellCont hShellBound
    change ((∑i:N,eN i)+(∑i:P,eP i)-W0*(C6+δ))*m0≤E0+(Fintype.card (N⊕T):ℝ)/2*m0 at Lo
    have hBaseN:(-δ*(∑i:N,(s i.1^6)⁻¹))≤∑i:N,eN i:=by
      have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset N)) (fun i _=> (abs_le.mp (hEN i)).1)
      simp_rw [←neg_mul,←Finset.mul_sum] at H
      exact H
    have hBaseP:(-δ*(∑i:P,(s i.1^6)⁻¹))≤∑i:P,eP i:=by
      have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset P)) (fun i _=> (abs_le.mp (hEP i)).1)
      simp_rw [←neg_mul,←Finset.mul_sum] at H
      exact H
    have hWeights:(∑i:N,(s i.1^6)⁻¹)+(∑i:P,(s i.1^6)⁻¹)=∑i:S,(s i^6)⁻¹:=by
      have H:=(londonNuclearAssignmentEquiv home).sum_comp (fun i:S=>(s i^6)⁻¹)
      rw [Fintype.sum_sum_type] at H
      exact H
    have hBase:(-2*δ*W6)≤(∑i:N,eN i)+(∑i:P,eP i):=by
      have H:=mul_le_mul_of_nonneg_left hSumWeight hδ.le
      rw [←hWeights] at H
      nlinarith only [hBaseN,hBaseP,H]
    have hWeight:W0≤W6:=actual_london_neutral_subtype_weight_le home y
    have hCoeff:0≤C6+δ:=add_nonneg hC hδ.le
    have hLoBase:-(C6+τ)*W6≤(∑i:N,eN i)+(∑i:P,eP i)-W0*(C6+δ):=by
      have H:=mul_le_mul_of_nonneg_right hWeight hCoeff
      unfold δ at hBase H ⊢
      nlinarith only [hBase,H]
    have hm0:0≤m0:=Finset.sum_nonneg (fun σ _=>integral_nonneg (fun _=>sq_nonneg _))
    have H:-(C6+τ)*W6*m0≤E0+(Fintype.card (N⊕T):ℝ)/2*m0:=(mul_le_mul_of_nonneg_right hLoBase hm0).trans Lo
    have Henergy:=actual_london_global_assignment_energy μ b y ell hEll hSepEll home Ψ
    change m0=londonSpinfulMass μ φ ∧ E0=londonSpinfulLiteralEnergy μ b (londonLiteralCorrectedPotential b χ y) φ at Henergy
    have hNc:Fintype.card (N⊕T)=Fintype.card S:=Fintype.card_congr f
    rw [Henergy.1,Henergy.2,hNc] at H
    exact H
  have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset (S→Option S))) (fun home _=>Hassign home)
  have HIMS:=actual_london_spinful_integrated_IMS μ hDim b χ hCut.1 hCut.2.1 y Ψ hΨ hΨS
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,HIMS.1,HIMS.2] at H
  exact H

/-- Any nonempty spin-restricted subset of the normalized compact
fermionic core inherits the very same uniform lower bound on its
energy infimum. No spin-sector constant or dimension enters. -/
theorem actual_london_global_uniform_C6_core_infimum
    (hDim:Module.finrank ℝ E=3)(hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1){τ:ℝ}(hτ:0<τ):
    ∃R₀:ℝ,1<R₀∧∀(S:Type v)[Fintype S][DecidableEq S],
    ∀(y:S→E)(R:ℝ),R₀≤R→(∀i:S,∃j:S,j≠i)→
    (∀i j:S,i≠j→R≤dist (y i) (y j))→
    ∀sector:Set ((S→E)→(S→Fin 2)→ℂ),
    sector.Nonempty→(∀Ψ∈sector,londonSpinfulMass μ Ψ=1)→
    (∀Ψ∈sector,∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→
    (∀Ψ∈sector,∀σ,HasCompactSupport (fun q=>Ψ q σ))→
    (∀Ψ∈sector,∀i j:S,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -Ψ q σ)→
    -(Fintype.card S:ℝ)/2-(londonActualCanonicalC6 μ hDim b e₀ he₀+τ)*londonWeight (fun i j=>dist (y i) (y j))≤
    sInf ((londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y)) '' sector):=by
  obtain ⟨R₀,hR,hLo⟩:=actual_london_global_uniform_C6_lower μ hDim hVolume b e₀ he₀ hτ
  refine ⟨R₀,hR,?_⟩
  intro S _ _ y R hR0 hOther hSep sector hn hm hSm hSp hAnti
  apply le_csInf (hn.image _)
  rintro x ⟨ψ,hψ,rfl⟩
  have H:=hLo S y R hR0 hOther hSep ψ (hSm ψ hψ) (hSp ψ hψ) (hAnti ψ hψ)
  dsimp only at H
  rw [hm ψ hψ,mul_one,mul_one] at H
  linarith only [H]

#print axioms actual_london_global_uniform_C6_lower
#print axioms actual_london_global_uniform_C6_core_infimum
end
end LondonLower
