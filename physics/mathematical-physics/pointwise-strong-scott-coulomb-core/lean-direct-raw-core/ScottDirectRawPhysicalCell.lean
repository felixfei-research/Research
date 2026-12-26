import ScottRawPhysicalMass

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
variable {Ω:Type*} [MeasurableSpace Ω]
variable (μ:Measure Ω) [SFinite μ]
local instance : InnerProductSpace ℝ (Lp V 2 μ) := InnerProductSpace.complexToReal
variable {ι ηn:Type*} [Fintype ι] [Fintype ηn]

/-- Direct local physical cell. The sole tag graph is the uncut strong
L² Laplacian graph. Both cutoff graphs, their tag L¹ membership and
convergence, the mass scale, cutoff force equation and bound follow.
The product-space repulsion graph and physical operator/domain
identifications are explicitly retained. -/
structure PhysicalDirectRawCell (d e:Space→ℝ)(K M E0 E1 B0:ℝ):Prop where
  witness : ∃ (U TU A0 W0:Space→Lp V 2 μ)(seqTag:ℕ→Space→Lp V 2 μ)
      (a b:Space→ℝ)(C Da Db La L:ℝ)(z:ηn→ℝ)(cn:ηn→Space)
      (B:ℕ→(Lp V 2 μ)→L[ℂ] (Lp V 2 μ))
      (Gp Tp:Ω×Space→V)(seq:ℕ→Ω→Space→V)(s:ℝ)(c:Ω→ι→Space)
      (h:TagGraphApprox U TU seqTag),
    let P:=Classical.choose (actual_tag_gradient_exists U TU seqTag h)
    let G:=fun x=>b x • U x
    let T:=tagCutoffNegLap U TU P b
    let A:=fun x=>b x • A0 x
    let W:=fun x=>b x • W0 x
    TagCutoff a Da ∧ TagCutoff b Db ∧ 0≤C ∧ 0≤La ∧ 0≤L ∧ NestedDerivativeCutoffs a b ∧
    (∀ x,|tagLaplacian a x|≤La) ∧ (∀ x,|tagLaplacian b x|≤L) ∧
    (∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0) ∧
    (∀ x∈ball (0:Space) 1,b x=1) ∧
    (∀ j,0≤z j) ∧
    (∀ᵐ x ∂volume,TU x+A0 x+W0 x=tagNuclearPotential z cn x • U x) ∧
    (∀ᵐ x ∂volume,0≤(⟪U x,A0 x⟫_ℂ).re) ∧
    (∀ᵐ x ∂volume,0≤(⟪U x,W0 x⟫_ℂ).re) ∧
    ((∑ j,z j)≤C ∨ ∀ x∈ball (0:Space) 4, |tagNuclearPotential z cn x|≤C) ∧
    MemLp A 2 volume ∧ MemLp W 2 volume ∧
    (∀ n u,0≤(⟪u,B n u⟫_ℂ).re) ∧
    Tendsto (fun n=>∫ x:Space,‖B n (G x)-A x‖^2) atTop (𝓝 0) ∧
    MemLp Gp 2 (μ.prod volume) ∧ MemLp Tp 2 (μ.prod volume) ∧
    (∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y)) ∧
    (∀ n,MemLp (fun u:Ω×Space=>seq n u.1 u.2) 2 (μ.prod volume)) ∧
    (∀ n,MemLp (fun u:Ω×Space=>realNegLap (seq n u.1) u.2) 2 (μ.prod volume)) ∧
    Tendsto (fun n=>∫ u:Ω×Space,‖seq n u.1 u.2-Gp u‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ u:Ω×Space,‖realNegLap (seq n u.1) u.2-Tp u‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    0≤s ∧ (∀ j,Measurable (fun y=>c y j)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,G x y=Gp (y,x)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,T x y=Tp (y,x)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,W x y=productSmoothedRepulsion s 0 c (y,x) • G x y) ∧
    d=ᵐ[volume.restrict (ball (0:Space) 4)] (fun x=>‖U x‖^2) ∧
    ContinuousOn d (ball (0:Space) 1) ∧ IntegrableOn e (ball (0:Space) 4) ∧
    IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 4) ∧
    (∫ x in ball (0:Space) 4,e x)≤E0 ∧
    (∫ x in ball (0:Space) 4,|d x-e x|)≤E1 ∧
    B0≤K ∧ tagUniformForceCoeff C Da Db L*B0≤K

set_option maxHeartbeats 1500000 in
theorem physical_force_cell_from_direct_raw (d e:Space→ℝ){K M E0 E1 B0:ℝ}
    (hM0:0≤M)(hBudget:E0+E1≤B0*M)
    (data:PhysicalDirectRawCell (V:=V) μ (ι:=ι) (ηn:=ηn) d e K M E0 E1 B0):
    PhysicalForceCellHardyDerived (V:=V) μ (ι:=ι) d K M :=by
  obtain ⟨U,TU,A0,W0,seqTag,a,b,C,Da,Db,La,L,z,cn,B,Gp,Tp,seq,s,c,h,
    ha,hb,hC,hLa,hL,hn,hLaB,hLb,hLs,hOne,hz,hEq,hApos,hWpos,hCoulomb,hAL,hWL,
    hB,hApproxA,hGp,hTp,hCprod,hSeq,hSeqT,hErr,hTErr,hs,hc,hGrep,hTrep,hWrep,
    hRep4,hd,he,hRaw,hE0,hE1,hB0,hCoeff⟩:=data.witness
  let P:=Classical.choose (actual_tag_gradient_exists U TU seqTag h)
  have hP:TagGradientApprox P seqTag:=Classical.choose_spec (actual_tag_gradient_exists U TU seqTag h)
  let G:=fun x=>b x • U x
  let T:=tagCutoffNegLap U TU P b
  let A:=fun x=>b x • A0 x
  let W:=fun x=>b x • W0 x
  let Ta:=tagCutoffNegLap U TU P a
  have hoa:TagGraphApprox (fun x=>a x • U x) Ta (fun n x=>a x • seqTag n x):=
    actual_cutoff_graph_approx U TU seqTag P a ha hLa hLaB h hP
  have hob:TagGraphApprox G T (fun n x=>b x • seqTag n x):=
    actual_cutoff_graph_approx U TU seqTag P b hb hL hLb h hP
  obtain ⟨hGi,hGL,hTi,hTL,hCtag,hStag,hErrTag,hTErrTag⟩:=
    actual_cutoff_compact_l1_graph U TU seqTag P b hb hL hLb hLs h hP
  have hMass:=tag_local_mass_from_raw_comparison U d e h.hU hRep4 he hRaw
  have hM:tagLocalMass U≤B0*M:=by linarith
  obtain ⟨hMG,hFL,hForce⟩:=actual_uniform_inner_force U TU Ta T A0 W0 seqTag P a b ha hb hC hL hn hLb hLs
    h hoa hob hP z cn hz hEq hApos hWpos hCoulomb
  have hEqb:=actual_inner_force_equation U TU T A0 W0 A W seqTag P b (tagNuclearPotential z cn)
    hb hL hLb h hob hP hEq (ae_of_all _ (fun _=>rfl)) (ae_of_all _ (fun _=>rfl))
  have hK0:0≤tagUniformForceCoeff C Da Db L:=by
    unfold tagUniformForceCoeff tagNuclearForceCoeff tagCaccEnergyCoeff
    positivity
  have hMassK:(∫ x:Space,‖G x‖^2)≤K*M:=hMG.trans (hM.trans (mul_le_mul_of_nonneg_right hB0 hM0))
  have hForceK:(∫ x:Space,‖physicalInnerForce U b (tagNuclearPotential z cn) P x‖^2)≤K*M:=
    hForce.trans ((mul_le_mul_of_nonneg_left hM hK0).trans (by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hCoeff hM0))
  have hRep1: d=ᵐ[volume.restrict (ball (0:Space) 1)] (fun x=>‖G x‖^2):=by
    have hsB:ball (0:Space) 1⊆ball (0:Space) 4:=ball_subset_ball (by norm_num)
    have hrep:=hRep4.filter_mono (ae_mono (Measure.restrict_mono_set volume hsB))
    filter_upwards [hrep,ae_restrict_mem (μ:=volume) (measurableSet_ball : MeasurableSet (ball (0:Space) 1))] with x hx hxb
    change d x=‖b x • U x‖^2
    rw [hOne x hxb,one_smul]
    exact hx
  exact ⟨G,T,A,W,physicalInnerForce U b (tagNuclearPotential z cn) P,(fun n x=>b x • seqTag n x),
    B,Gp,Tp,seq,s,c,hGi,hGL,hTi,hTL,hAL,hWL,hFL,
    hCtag,hStag,hErrTag,hTErrTag,hB,hApproxA,hGp,hTp,hCprod,hSeq,hSeqT,hErr,hTErr,
    hs,hc,hGrep,hTrep,hWrep,hEqb,hMassK,hForceK,hd,hRep1⟩

theorem direct_raw_cell_b1_error (d e:Space→ℝ){K M E0 E1 B0:ℝ}
    (data:PhysicalDirectRawCell (V:=V) μ (ι:=ι) (ηn:=ηn) d e K M E0 E1 B0):
    IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e x|)≤E1:=by
  obtain ⟨U,TU,A0,W0,seqTag,a,b,C,Da,Db,La,L,z,cn,B,Gp,Tp,seq,s,c,h,
    ha,hb,hC,hLa,hL,hn,hLaB,hLb,hLs,hOne,hz,hEq,hApos,hWpos,hCoulomb,hAL,hWL,
    hB,hApproxA,hGp,hTp,hCprod,hSeq,hSeqT,hErr,hTErr,hs,hc,hGrep,hTrep,hWrep,
    hRep4,hd,he,hRaw,hE0,hE1,hB0,hCoeff⟩:=data.witness
  exact ⟨(raw_error_b1_from_b4 d e hRaw).1,(raw_error_b1_from_b4 d e hRaw).2.trans hE1⟩

end
end ScottFourier
#print axioms ScottFourier.physical_force_cell_from_direct_raw
#print axioms ScottFourier.direct_raw_cell_b1_error
