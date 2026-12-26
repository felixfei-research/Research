import NativeFockR106

/-! Integrated corrected stability form on collision-free smooth
compact finite Fock states. All scalar and original form integrals,
and the support-window parameters, are established automatically. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem physical_core_form_integrated_coercivity
    (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (hfree:∀ X∈tsupport (jointFockMass K ψ),Function.Injective X)
    (hNorm:(∫ X,jointFockMass K ψ X ∂particleVolume ι)=1)
    (c0 α C:ℝ)(hc0:0<c0)(hα:0<α)
    (hC1:16*shortHUnitTrace fixedRadialH≤C)(hC2:4*shortRUnitTrace fixedRadialD+correctedScalarConstant≤C)
    (hcap:C*α*globalRadius c0 α≤1/4):
    3/4*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
    C*α*(∫ X,frameRadiusCost X c0 α*jointFockMass K ψ X ∂particleVolume ι)-
    C*α*globalRadius c0 α*(Fintype.card ι:ℝ)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι := by
  let μ:=particleVolume ι
  let P:=jointFockMass K ψ
  let T:=fun X=>physicalLocalKinetic K (coreElectronicPartial ψ X)
  let Q:=fun X=>frameRadiusCost X c0 α*P X
  let N:ℝ:=Fintype.card ι
  let M:=globalRadius c0 α
  let A:=fun X=>3/4*T X-C*α*Q X-C*α*M*N*P X
  have hPData:=actual_fock_mass_C1 K ψ hs hc
  obtain ⟨δ,S,hδ,hS,hsep,hwin⟩:=compact_collisionfree_core_windows P hPData.2.1 hfree c0 α hc0 hα
  have hH:=core_original_physical_form_integrable K ψ hs hc hfree α
  have hEq:=core_integrated_physical_form_identity K ψ hs hc hB δ S c0 α hδ hS hc0 hα hsep hwin hH
  have hP:Integrable P μ:=core_mass_integrable K ψ hs hc
  have hT:Integrable T μ:=core_kinetic_integrable K ψ hs hc
  have hQ:Integrable Q μ:=core_radius_cost_integrable P hPData.1.continuous hPData.2.1 hfree c0 α hc0 hα
  have hA:Integrable A μ:=((hT.const_mul (3/4)).sub (hQ.const_mul (C*α))).sub (hP.const_mul (C*α*M*N))
  have hAe:A≤ᵐ[μ](fun X=>coreCorrectedShiftedForm K ψ X c0 α):=by
    filter_upwards [core_corrected_shifted_coercivity_ae K ψ hs hc hB c0 α C hc0 hα hC1 hC2 hcap] with X HX
    have hG:=shiftedNumberActual_nonneg K (fixedLongShift X c0 α) (fun n z=>ψ n (X,z))
    dsimp only [A,T,Q,N,M,P]
    linarith only [HX,hG]
  have HI:=integral_mono_ae hA hEq.1 hAe
  rw [hEq.2] at HI
  have h1:(∫ X,A X ∂μ)=3/4*(∫ X,T X ∂μ)-C*α*(∫ X,Q X ∂μ)-C*α*M*N*(∫ X,P X ∂μ):=by
    unfold A
    have H1:=integral_sub ((hT.const_mul (3/4)).sub (hQ.const_mul (C*α))) (hP.const_mul (C*α*M*N))
    have H2:=integral_sub (hT.const_mul (3/4)) (hQ.const_mul (C*α))
    simp only [Pi.sub_apply] at H1
    rw [H1,H2]
    simp only [integral_const_mul]
  rw [h1,show (∫ X,P X ∂μ)=1 from hNorm,mul_one] at HI
  exact HI

end NeutralFrohlichFock
