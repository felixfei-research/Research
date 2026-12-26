import LondonActualLocalSpinFormReadouts
import LondonActualSpinfulExteriorFree
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {A I:Type*}[Fintype A][DecidableEq A][Fintype I][DecidableEq I]

def londonSubgroupWave (p:A→Prop)[DecidablePred p](Ψ:(A→E)→(A→Fin 2)→ℂ):
    ((Subtype p⊕Subtype (fun a=>¬p a))→E)→((Subtype p⊕Subtype (fun a=>¬p a))→Fin 2)→ℂ:=
  londonRebasedWave (Equiv.sumCompl p) 0 Ψ

lemma london_subgroup_wave_antisym (p:A→Prop)[DecidablePred p](Ψ:(A→E)→(A→Fin 2)→ℂ)
    (hAnti:∀i j:Subtype p,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap i.1 j.1 k)) (fun k=>σ (Equiv.swap i.1 j.1 k))= -Ψ q σ)
    (i j:Subtype p)(hij:i≠j)(q:(Subtype p⊕Subtype (fun a=>¬p a))→E)(σ:(Subtype p⊕Subtype (fun a=>¬p a))→Fin 2):
    londonSubgroupWave p Ψ (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k)) (fun k=>σ (Equiv.swap (Sum.inl i) (Sum.inl j) k))=
      -londonSubgroupWave p Ψ q σ:=by
  let e:=Equiv.sumCompl p
  have hSwap(k:A):Equiv.swap (Sum.inl i) (Sum.inl j) (e.symm k)=e.symm (Equiv.swap i.1 j.1 k):=by
    have hi:e (Sum.inl i)=i.1:=rfl
    have hj:e (Sum.inl j)=j.1:=rfl
    by_cases h:k=i.1
    · rw [h]
      simp only [←hi,←hj,e.symm_apply_apply,Equiv.swap_apply_left]
    · by_cases h':k=j.1
      · rw [h']
        simp only [←hi,←hj,e.symm_apply_apply,Equiv.swap_apply_right]
      · have hi':e.symm k≠Sum.inl i:=by intro H;apply h;rw [←hi,←H,e.apply_symm_apply]
        have hj':e.symm k≠Sum.inl j:=by intro H;apply h';rw [←hj,←H,e.apply_symm_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hi' hj',Equiv.swap_apply_of_ne_of_ne h h']
  have hX:londonAssignmentRebase e (0:A→E) (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k))=
      fun k=>londonAssignmentRebase e (0:A→E) q (Equiv.swap i.1 j.1 k):=by
    funext k;simp_rw [london_assignment_rebase_apply];rw [hSwap];rfl
  have hS:londonRebasedSpin e (fun k=>σ (Equiv.swap (Sum.inl i) (Sum.inl j) k))=
      fun k=>londonRebasedSpin e σ (Equiv.swap i.1 j.1 k):=by
    funext k;simp_rw [london_rebased_spin_apply];rw [hSwap]
  unfold londonSubgroupWave londonRebasedWave
  change Ψ (londonAssignmentRebase e 0 (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k)))
      (londonRebasedSpin e (fun k=>σ (Equiv.swap (Sum.inl i) (Sum.inl j) k)))= -Ψ (londonAssignmentRebase e 0 q) (londonRebasedSpin e σ)
  rw [hX,hS]
  exact hAnti i j hij _ _

/-- Subgroup physical reindexing has exactly the original mass and
selected kinetic, including entangled spectators and their spin labels. -/
theorem actual_london_subgroup_kinetic_mass (p:A→Prop)[DecidablePred p](b:I→E)(Ψ:(A→E)→(A→Fin 2)→ℂ):
    londonSpinfulMass μ (londonSubgroupWave p Ψ)=londonSpinfulMass μ Ψ∧
    londonSpinKineticSub μ b (londonSubgroupWave p Ψ) (Sum.inl:Subtype p→Subtype p⊕Subtype (fun a=>¬p a))=
      londonSpinKineticSub μ b Ψ (Subtype.val:Subtype p→A):=by
  unfold londonSubgroupWave
  exact ⟨(actual_london_rebased_energy_form μ (Equiv.sumCompl p) 0 b (fun _=>0) Ψ).1,
    actual_london_rebased_kinetic_sub μ (Equiv.sumCompl p) 0 b Ψ Sum.inl⟩

/-- Transfer any selected-coordinate multiplication operator, not a
factorization of the correlated physical wave. -/
theorem actual_london_subgroup_weighted (p:A→Prop)[DecidablePred p](Ψ:(A→E)→(A→Fin 2)→ℂ)
    (W:(Subtype p→E)→ℝ):
    londonSpinWeighted μ (londonSubgroupWave p Ψ) (fun q=>W (fun i=>q (Sum.inl i)))=
      londonSpinWeighted μ Ψ (fun q=>W (fun i=>q i.1)):=by
  let e:=Equiv.sumCompl p
  have H:=london_spin_weighted_rebase μ e (0:A→E) Ψ (fun q=>W (fun i:Subtype p=>q i.1))
  have hEq:(fun q:(Subtype p⊕Subtype (fun a=>¬p a))→E=>W (fun i:Subtype p=>londonAssignmentRebase e (0:A→E) q i.1))=
      fun q=>W (fun i:Subtype p=>q (Sum.inl i)):=by
    funext q;congr 1;funext i
    have hi:e (Sum.inl i)=i.1:=rfl
    rw [←hi,london_assignment_rebase_apply,e.symm_apply_apply];simp
  rw [hEq] at H
  exact H

/-- Genuine ionic block bound on an arbitrary selected subset, with
all energies and both repulsion halves still expressed in the full
coordinate wave, ready for exact global summation. -/
theorem actual_london_general_subgroup_ionic (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃θ c:ℝ,0<θ ∧ θ<1/2 ∧ 0<c ∧
      ∀(A:Type v)[Fintype A][DecidableEq A](p:A→Prop)[DecidablePred p],Fintype.card (Subtype p)≠1→
      ∀Ψ:(A→E)→(A→Fin 2)→ℂ,(∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
      (∀i j:Subtype p,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap i.1 j.1 k)) (fun k=>σ (Equiv.swap i.1 j.1 k))= -Ψ q σ)→
      ∀W:E→ℝ,Continuous W→∀d:ℝ,0≤d→d≤c/8→(∀x,0≤W x ∧ W x≤d)→∀e:ℝ,|e|≤c/4→
      (e+θ*((Fintype.card (Subtype p):ℝ)-1)+(c/2)*|((Fintype.card (Subtype p):ℝ)-1)|)*londonSpinfulMass μ Ψ≤
        londonSpinKineticSub μ b Ψ (Subtype.val:Subtype p→A)+((Fintype.card (Subtype p):ℝ)/2)*londonSpinfulMass μ Ψ-
        londonSpinWeighted μ Ψ (fun q=>∑i:Subtype p,‖q i.1‖⁻¹)+
        londonSpinWeighted μ Ψ (fun q=>(1/4:ℝ)*∑i:Subtype p,∑j:Subtype p,‖q i.1-q j.1‖⁻¹)-
        londonSpinWeighted μ Ψ (fun q=>∑i:Subtype p,W (q i.1)):=by
  obtain ⟨θ,c,hθ,hθ1,hc,hI⟩:=actual_london_spinful_ionic_shell_paid μ hDim b
  refine ⟨θ,c,hθ,hθ1,hc,?_⟩
  intro A _ _ p _ hn Ψ hΨ hΨS hAnti W hW d hd hdc hB e he
  let Ξ:=londonSubgroupWave p Ψ
  have hΞ:=actual_london_rebased_compact_core (Equiv.sumCompl p) 0 Ψ hΨ hΨS
  have H:=hI (Subtype p) (Subtype (fun a=>¬p a)) hn Ξ hΞ.1 hΞ.2 (london_subgroup_wave_antisym p Ψ hAnti) W hW.measurable d hd hdc hB e he
  have HM:=actual_london_subgroup_kinetic_mass μ p b Ψ
  have HA:=actual_london_local_onebody_readout μ hDim b Ξ hΞ.1 hΞ.2
  have HR:=actual_london_local_half_repulsion_readout μ hDim Ξ (fun σ=>(hΞ.1 σ).continuous) hΞ.2
  have HS:londonSpinfulAssignedIonicShell μ W Ξ=londonSpinWeighted μ Ξ (fun q=>∑i:Subtype p,W (q (Sum.inl i))):=by
    rw [london_local_shell_readout μ Ξ (fun _=>W) (fun σ=>(hΞ.1 σ).continuous) hΞ.2 (fun _=>hW)]
    rfl
  rw [HA,HR,HS] at H
  simp only [Ξ,HM.1,HM.2] at H
  have H1:=actual_london_subgroup_weighted μ p Ψ (fun q=>∑i:Subtype p,‖q i‖⁻¹)
  have H2:=actual_london_subgroup_weighted μ p Ψ (fun q=>(1/4:ℝ)*∑i:Subtype p,∑j:Subtype p,‖q i-q j‖⁻¹)
  have H3:=actual_london_subgroup_weighted μ p Ψ (fun q=>∑i:Subtype p,W (q i))
  rw [H1,H2,H3] at H
  exact H

#print axioms actual_london_subgroup_kinetic_mass
#print axioms actual_london_subgroup_weighted
#print axioms actual_london_general_subgroup_ionic
end
end LondonLower
