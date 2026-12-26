import LondonActualGroupedUniformLower
import LondonActualNeutralAssignmentEquiv
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 50000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S J A B I:Type*}[Fintype S][DecidableEq S][Fintype J][DecidableEq J]
  [Fintype A][DecidableEq A][Fintype B][DecidableEq B][Fintype I][DecidableEq I]

def londonNuclearAssignmentEquiv (home:J→Option S):(LondonNeutralNuclei home⊕LondonIonicNuclei home)≃S:=
  Equiv.sumCompl (fun i:S=>Fintype.card (LondonAssignmentFiber home (some i))=1)

lemma london_assignment_grouped_nuclei (home:J→Option S)(y:S→E):
    londonGroupedNuclei (fun i:LondonNeutralNuclei home=>y i.1) (fun i:LondonIonicNuclei home=>y i.1)=
    y ∘ londonNuclearAssignmentEquiv home:=by funext i;cases i <;> rfl

lemma london_assignment_grouped_electrons (home:J→Option S)(y:S→E)(q:(LondonNeutralNuclei home⊕LondonDefectElectrons home)→E):
    londonGroupedElectrons (fun i:LondonNeutralNuclei home=>y i.1) (fun i:LondonIonicNuclei home=>y i.1) (londonSpectatorHome home) q=
    londonAssignmentRebase (londonNeutralAssignmentEquiv home) (londonAssignmentOrigin y home) q ∘ londonNeutralAssignmentEquiv home:=by
  funext i
  rw [Function.comp_apply,london_assignment_rebase_apply,Equiv.symm_apply_apply]
  cases i with
  | inl i=>
    unfold londonAssignmentOrigin
    rw [(actual_london_neutral_assignment_equiv home).1 i]
    rfl
  | inr j=>
    rw [(actual_london_neutral_assignment_equiv home).2.1 j]
    have H:=london_spectator_home_readout home j
    unfold londonGroupedElectrons londonGroupedOrigins londonAssignmentOrigin
    rw [←H]
    cases h:londonSpectatorHome home j <;> simp [h]

lemma london_literal_coulomb_reindex (eN:A≃S)(eE:B≃J)(y:S→E)(q:J→E):
    londonLiteralCoulombPotential (y ∘ eN) (q ∘ eE)=londonLiteralCoulombPotential y q:=by
  unfold londonLiteralCoulombPotential
  have HN:(∑i:A,∑j:A,londonCoulombKernel (y (eN i)) (y (eN j)))=∑i:S,∑j:S,londonCoulombKernel (y i) (y j):=by
    calc
      _=∑i:A,∑j:S,londonCoulombKernel (y (eN i)) (y j):=Finset.sum_congr rfl (fun i _=>eN.sum_comp (fun j=>londonCoulombKernel (y (eN i)) (y j)))
      _=_:=eN.sum_comp (fun i=>∑j:S,londonCoulombKernel (y i) (y j))
  have HE:(∑i:B,∑j:B,londonCoulombKernel (q (eE i)) (q (eE j)))=∑i:J,∑j:J,londonCoulombKernel (q i) (q j):=by
    calc
      _=∑i:B,∑j:J,londonCoulombKernel (q (eE i)) (q j):=Finset.sum_congr rfl (fun i _=>eE.sum_comp (fun j=>londonCoulombKernel (q (eE i)) (q j)))
      _=_:=eE.sum_comp (fun i=>∑j:J,londonCoulombKernel (q i) (q j))
  have HC:(∑i:A,∑j:B,londonCoulombKernel (y (eN i)) (q (eE j)))=∑i:S,∑j:J,londonCoulombKernel (y i) (q j):=by
    calc
      _=∑i:A,∑j:J,londonCoulombKernel (y (eN i)) (q j):=Finset.sum_congr rfl (fun i _=>eE.sum_comp (fun j=>londonCoulombKernel (y (eN i)) (q j)))
      _=_:=eN.sum_comp (fun i=>∑j:J,londonCoulombKernel (y i) (q j))
  simp only [Function.comp_apply]
  rw [HN,HE,HC]

/-- All original physical nuclear/electron labels are bijective;
the defect-electron cardinal equals the ionic-nucleus cardinal
for a neutral molecule, and no ionic fiber has one electron. -/
theorem actual_london_assignment_group_card (home:S→Option S):
    Fintype.card (LondonDefectElectrons home)=Fintype.card (LondonIonicNuclei home)∧
    (∀i:LondonIonicNuclei home,londonIonicElectronCount (londonSpectatorHome home) i≠1):=by
  have H:=Fintype.card_congr (londonNuclearAssignmentEquiv home)
  rw [Fintype.card_sum] at H
  have H':=(actual_london_neutral_assignment_equiv home).2.2
  refine ⟨by omega,?_⟩
  intro i h
  have hC:Fintype.card {j:LondonDefectElectrons home//londonSpectatorHome home j=some i}=
      londonIonicElectronCount (londonSpectatorHome home) i:=by rw [Fintype.card_subtype];rfl
  rw [←hC,actual_london_ionic_spectator_count] at h
  exact i.2 h

lemma london_assignment_spectator_original_home (home:J→Option S)(j:LondonDefectElectrons home):
    home (londonNeutralAssignmentEquiv home (Sum.inr j))=(londonSpectatorHome home j).map Subtype.val:=by
  rw [(actual_london_neutral_assignment_equiv home).2.1];exact (london_spectator_home_readout home j).symm

lemma london_grouped_shell_fiber_readout {N Q T:Type*}[Fintype N][DecidableEq N][Fintype Q][DecidableEq Q][Fintype T][DecidableEq T]
    (home:T→Option Q)(U:N→E→ℝ)(W:Q→E→ℝ)(V:E→ℝ)(q:(N⊕T)→E):
    londonGroupedShellDensity home U W V q=
      (∑i:N,U i (q (Sum.inl i)))+∑j:T,(home j).elim V W (q (Sum.inr j)):=by
  let F:=fun k:Option Q=>fun j:T=>(if home j=k then k.elim V W (q (Sum.inr j)) else 0)
  have hFiber(k:Option Q):londonDefectShellDensity (S:=N) home k (k.elim V W) q=∑j:T,F k j:=
    london_selected_fiber_sum home k (fun j=>k.elim V W (q j))
  have H:(∑k:Option Q,∑j:T,F k j)=∑j:T,(home j).elim V W (q (Sum.inr j)):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro j _
    rw [Finset.sum_eq_single (home j)]
    · simp [F]
    · intro k _ hk;simp [F,Ne.symm hk]
    · simp
  rw [Fintype.sum_option] at H
  unfold londonGroupedShellDensity
  have hFnone:londonDefectShellDensity (S:=N) home none V q=∑j:T,F none j:=hFiber none
  rw [hFnone]
  simp_rw [show ∀i:Q,londonDefectShellDensity (S:=N) home (some i) (W i) q=∑j:T,F (some i) j from fun i=>hFiber (some i)]
  linarith only [H]

/-- On each actual localized wave, the original corrected Coulomb
Hamiltonian is exactly the grouped one, including every derivative
shell, with identical normalization. -/
theorem actual_london_global_assignment_energy (b:OrthonormalBasis I ℝ E)(y:S→E)(ell:S→ℝ)(hEll:∀i,0<ell i)
    (hsep:∀i j,i≠j→ell i+ell j≤dist (y i) (y j))
    (home:J→Option S)(Ψ:(J→E)→(J→Fin 2)→ℂ):
    let N:=LondonNeutralNuclei home
    let P:=LondonIonicNuclei home
    let T:=LondonDefectElectrons home
    let yN:=fun i:N=>y i.1
    let yP:=fun i:P=>y i.1
    let U:=fun i:N=>londonIMSLocalShell (ell i.1)
    let W:=fun i:P=>londonIMSLocalShell (ell i.1)
    let V:=londonLiteralShell b (londonGlobalIMS y ell)
    let f:=londonNeutralAssignmentEquiv home
    let a:=londonAssignmentOrigin y home
    let φ:=londonSpinfulLocalized (londonGlobalIMS y ell) home Ψ
    let ψ:=londonRebasedWave f a φ
    londonSpinfulMass μ ψ=londonSpinfulMass μ φ∧
    londonSpinfulLiteralEnergy μ b (fun q=>londonLiteralCoulombPotential (londonGroupedNuclei yN yP)
      (londonGroupedElectrons yN yP (londonSpectatorHome home) q)-
      londonGroupedShellDensity (londonSpectatorHome home) U W V q) ψ=
      londonSpinfulLiteralEnergy μ b (londonLiteralCorrectedPotential b (londonGlobalIMS y ell) y) φ:=by
  intro N P T yN yP U W V f a φ ψ
  have H:=actual_london_rebased_energy_form μ f a b (londonLiteralCorrectedPotential b (londonGlobalIMS y ell) y) φ
  refine ⟨H.1,?_⟩
  rw [←H.2]
  unfold londonSpinfulLiteralEnergy
  apply Finset.sum_congr rfl;intro σ _
  apply integral_congr_ae;filter_upwards [] with q
  change londonLiteralComplexEnergyDensity b _ (fun x=>ψ x σ) q=londonLiteralComplexEnergyDensity b _ (fun x=>ψ x σ) q
  by_cases h:ψ q σ=0
  · simp [londonLiteralComplexEnergyDensity,h]
  have hC:londonLiteralCoulombPotential (londonGroupedNuclei yN yP) (londonGroupedElectrons yN yP (londonSpectatorHome home) q)=
      londonLiteralCoulombPotential y (londonAssignmentRebase f a q):=by
    rw [london_assignment_grouped_nuclei,london_assignment_grouped_electrons,london_literal_coulomb_reindex]
  have hG:=actual_london_rebased_assignment_geometry b y ell hEll hsep home f Ψ q σ h
  have hS:londonGroupedShellDensity (londonSpectatorHome home) U W V q=∑j:J,V (londonAssignmentRebase f a q j):=by
    rw [london_grouped_shell_fiber_readout]
    trans ∑i:N⊕T,V (londonAssignmentRebase f a q (f i))
    · rw [Fintype.sum_sum_type]
      congr 1
      · apply Finset.sum_congr rfl;intro i _
        exact (hG.1 (Sum.inl i) i.1 ((actual_london_neutral_assignment_equiv home).1 i)).2.symm
      · apply Finset.sum_congr rfl;intro j _
        have ho:=london_assignment_spectator_original_home home j
        cases hj:londonSpectatorHome home j with
        | none=>
          rw [hj] at ho
          have Hq:londonAssignmentRebase f a q (f (Sum.inr j))=q (Sum.inr j):=by
            rw [london_assignment_rebase_apply,f.symm_apply_apply]
            unfold a londonAssignmentOrigin;rw [ho];simp
          simp [hj,Hq]
        | some i=>
          rw [hj] at ho
          exact (hG.1 (Sum.inr j) i.1 ho).2.symm
    · exact f.sum_comp (fun j:J=>V (londonAssignmentRebase f a q j))
  unfold londonLiteralComplexEnergyDensity londonLiteralCorrectedPotential
  dsimp only
  rw [hC,hS]

/-- Restricting actual nonnegative pair weights to singly occupied
nuclear sites cannot increase the full W6. -/
theorem actual_london_neutral_subtype_weight_le (home:J→Option S)(y:S→E):
    londonWeight (fun i j:LondonNeutralNuclei home=>dist (y i.1) (y j.1))≤
      londonWeight (fun i j:S=>dist (y i) (y j)):=by
  let p:=fun i:S=>Fintype.card (LondonAssignmentFiber home (some i))=1
  let f:=fun i j:S=>((dist (y i) (y j))^6)⁻¹
  have hdiag(i:S):f i i=0:=by simp [f]
  unfold londonWeight orderedPairWeight
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hi(i:S):(∑j∈Finset.univ.erase i,f i j)=∑j:S,f i j:=by rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag,add_zero]
  have hiN(i:LondonNeutralNuclei home):(∑j∈Finset.univ.erase i,f i.1 j.1)=∑j:LondonNeutralNuclei home,f i.1 j.1:=by rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag,add_zero]
  change (∑i:LondonNeutralNuclei home,∑j∈Finset.univ.erase i,f i.1 j.1)≤∑i:S,∑j∈Finset.univ.erase i,f i j
  simp_rw [hi,hiN]
  have H(i:LondonNeutralNuclei home):(∑j:LondonNeutralNuclei home,f i.1 j.1)≤∑j:S,f i.1 j:=by
    rw [←Finset.subtype_univ p,Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by unfold f;positivity)
  calc
    _≤∑i:LondonNeutralNuclei home,∑j:S,f i.1 j:=Finset.sum_le_sum (fun i _=>H i)
    _≤_:=by
      rw [←Finset.subtype_univ p,Finset.sum_subtype_eq_sum_filter (fun i:S=>∑j:S,f i j)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Finset.sum_nonneg (fun j _=>by unfold f;positivity))

#print axioms actual_london_assignment_group_card
#print axioms actual_london_global_assignment_energy
#print axioms actual_london_neutral_subtype_weight_le
end
end LondonLower
