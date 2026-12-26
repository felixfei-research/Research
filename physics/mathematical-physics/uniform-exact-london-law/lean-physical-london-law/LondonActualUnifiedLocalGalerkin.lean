import LondonActualParityGalerkinFamily
import LondonActualNeutralUniformFamily
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
universe w

/-- The actual local neutral ground together with parity-adapted finite families
spanning every prescribed finite list of Dirichlet form-domain vectors.
All spectral data are constructed uniformly for radial shells; no spectral
existence, gap or finite-family parity hypothesis is required from the caller. -/
theorem actual_london_unified_local_galerkin (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis (Fin 3) ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀C:ℝ,0≤C→∀ε:ℝ,0<ε→
      ∃L0:ℝ,0<L0 ∧ ∀L:ℝ,L0≤L→∀W:E→ℝ,∀hW:Measurable W,
        ∀hB:∀x:E,0≤W x ∧ W x≤C/L^2,
        (∀x:E,‖x‖≤L/2→W x=0)→
        (∀(A:E≃ₗᵢ[ℝ] E)(x:E),W (A x)=W x)→
        ∀(J:Type w)[Fintype J],∀(f:J→LondonAtomicH1Graph μ),(∀j,f j∈londonAtomicDirichlet μ L)→
        ∃(nE nO:ℕ)(u:Option (Fin nE ⊕ Fin nO)→LondonAtomicH1Graph μ)(a:Fin nE ⊕ Fin nO→ℝ),
          (∀i,u i∈londonAtomicDirichlet μ L) ∧
          (∀T:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ T (u none)=u none) ∧
          (∀i,londonAtomicReflection μ (u (some i))=u (some i) ∨ londonAtomicReflection μ (u (some i))= -(u (some i))) ∧
          (∀i,γ≤a i) ∧
          londonNeutralShellEnergy μ W (u none)=londonNeutralDirichletInf μ W L ∧
          |londonNeutralDirichletInf μ W L|<ε ∧ C/L^2<ε ∧
          londonWeightedSecondMoment μ (fun x:E=>(u none).1 x-(londonAtomicGroundL2 μ hDim) x)<ε ∧
          (∀i j,⟪(u i).1,(u j).1⟫_ℝ=if i=j then 1 else 0) ∧
          (∀i j,londonNeutralBilinear μ W hW ((hB 0).1.trans (hB 0).2) hB (u i) (u j)-
            londonNeutralDirichletInf μ W L*⟪(u i).1,(u j).1⟫_ℝ=if i=j then i.elim 0 a else 0) ∧
          (∀j,∃c:Option (Fin nE ⊕ Fin nO)→ℝ,f j=∑i,c i•u i):=by
  classical
  obtain ⟨Γ,hΓ,hU⟩:=actual_london_neutral_uniform_family μ hDim b
  refine ⟨Γ/4,by positivity,?_⟩
  intro C hC ε hε
  obtain ⟨L0,hL0,hF⟩:=hU C hC ε hε
  refine ⟨L0,hL0,?_⟩
  intro L hL W hW hB hSupp hRot J _ f hf
  obtain ⟨g,hg,hMg,hE,hPos,hEnergy,hShell,hMoment,hG,hGap⟩:=hF L hL W hW hB hSupp hRot
  have hδ:0≤C/L^2:=div_nonneg hC (sq_nonneg L)
  have hRad:∀x:E,W (-x)=W x:=fun x=>hRot (LinearIsometryEquiv.neg ℝ) x
  have hGe:londonAtomicReflection μ g=g:=hG _
  obtain ⟨nE,nO,ue,uo,ae,ao,hgE,hUE,hUO,hAE,hAO,hEE,hOO,hEO,hDE,hDO,hCross,hSpan⟩:=
    actual_london_parity_galerkin_family μ hDim W hW hδ hB hRad L g hg hMg hE hGe (by positivity:0<Γ/4) hGap f hf
  let u:Option (Fin nE ⊕ Fin nO)→LondonAtomicH1Graph μ:=fun i=>i.elim (ue none) (Sum.elim (fun j=>ue (some j)) uo)
  let a:Fin nE ⊕ Fin nO→ℝ:=Sum.elim ae ao
  let B:=londonNeutralBilinear μ W hW hδ hB
  let e:=londonNeutralDirichletInf μ W L
  have hMass(i j:Option (Fin nE ⊕ Fin nO)):⟪(u i).1,(u j).1⟫_ℝ=if i=j then 1 else 0:=by
    cases i with
    | none =>
      cases j with
      | none => simpa [u] using hEE none none
      | some j => cases j <;> simp [u,hEE,hEO]
    | some i =>
      cases j with
      | none => cases i with
        | inl i =>simp [u,hEE]
        | inr i => rw [real_inner_comm];simp [u,hEO]
      | some j =>
        cases i <;> cases j
        · simpa [u] using hEE (some _) (some _)
        · simp [u,hEO]
        · rw [real_inner_comm];simp [u,hEO]
        · simpa [u] using hOO _ _
  have hD(i j:Option (Fin nE ⊕ Fin nO)):B (u i) (u j)-e*⟪(u i).1,(u j).1⟫_ℝ=if i=j then i.elim 0 a else 0:=by
    cases i with
    | none =>
      cases j with
      | none =>simpa [u,B,e] using hDE none none
      | some j =>cases j with
        | inl j =>simpa [u,B,e] using hDE none (some j)
        | inr j =>simp [u,B,hCross,hEO]
    | some i =>
      cases j with
      | none =>cases i with
        | inl i =>simpa [u,B,e] using hDE (some i) none
        | inr i =>
          rw [show B (u (some (.inr i))) (u none)=B (u none) (u (some (.inr i))) from london_neutral_bilinear_symm .., real_inner_comm]
          simp [u,B,hCross,hEO]
      | some j =>
        cases i <;> cases j
        · simpa [u,B,e,a] using hDE (some _) (some _)
        · simp [u,B,hCross,hEO]
        · rw [show B _ _ = B _ _ from london_neutral_bilinear_symm ..,real_inner_comm];simp [u,B,hCross,hEO]
        · simpa [u,B,e,a] using hDO _ _
  refine ⟨nE,nO,u,a,?_,?_,?_,?_,?_,hEnergy,hShell,?_,hMass,hD,?_⟩
  · intro i;cases i with
    | none => exact (hUE none).1
    | some i =>cases i with
      | inl i =>exact (hUE (some i)).1
      | inr i =>exact (hUO i).1
  · intro T;change londonAtomicRotateGraph μ T (ue none)=ue none;rw [hgE];exact hG _
  · intro i;cases i with
    | inl i =>exact Or.inl (hUE (some i)).2
    | inr i =>exact Or.inr (hUO i).2
  · intro i;cases i with
    | inl i =>exact hAE i
    | inr i =>exact hAO i
  · change londonNeutralShellEnergy μ W (ue none)=e;rw [hgE];exact hE
  · change londonWeightedSecondMoment μ (fun x:E=>(ue none).1 x-(londonAtomicGroundL2 μ hDim) x)<ε
    rw [hgE];exact hMoment
  · intro j
    obtain ⟨c,d,hcd⟩:=hSpan j
    refine ⟨fun i=>i.elim (c none) (Sum.elim (fun i=>c (some i)) d),?_⟩
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    rw [Fintype.sum_option] at hcd
    change f j=c none•ue none+((∑i,c (some i)•ue (some i))+(∑i,d i•uo i))
    rw [hcd];abel
#print axioms actual_london_unified_local_galerkin
end
end LondonLower
