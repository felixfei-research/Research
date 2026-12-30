import ASEP1DRankCorrectedEndpointMeshLimit
import ASEP1DGenericGridSquareDriftError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem actualRankCorrectedEndpointMesh_energy_limit (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    Tendsto (fun n=>∫a in B,actualRankCorrectedEndpointMesh S F s t n a∂pathLaw S ρ hρ hρ1 p hp) atTop
      (𝓝 ((∫a in B,(actualRankCorrectedCylinderMartingale S ρ p hp R F t a)^2∂pathLaw S ρ hρ hρ1 p hp)-
        (∫a in B,(actualRankCorrectedCylinderMartingale S ρ p hp R F s a)^2∂pathLaw S ρ hρ hρ1 p hp))):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let E:ℝ:=(∫a in B,(M t a)^2∂μ)-(∫a in B,(M s a)^2∂μ)
  let G:=lineGeneratorLinear true S hS p hp L hL hZ F
  obtain ⟨C,hC⟩:=G.2.2.1
  let K:=rankDriftBound S p+C
  have hK:0≤K:=add_nonneg (rankDriftBound_nonneg S p hp) ((abs_nonneg _).trans (hC default))
  have hM:=actualRankCorrectedCylinderMartingale_natural S hS ρ hρ hρ1 p hp hpos R F
  have hL2:=actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos R F
  have hI:=actualRankCorrectedCylinderMartingale_incrementAE S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF
  have H:∀n:ℕ,∀e:ℝ,0<e→
      |(∫a in B,actualRankCorrectedEndpointMesh S F s t n a∂μ)-E|≤e*E+(1+e⁻¹)*((n+1:ℕ):ℝ)*(K*(rankMeshWidth s t n:ℝ))^2:=by
    intro n e he
    let d:=rankMeshWidth s t n
    let τ:=rankMeshTime s d
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    have heT:τ (n+1)=t:=rankMeshTime_end s t hst.le n
    have he0:τ 0=s:=by simp [τ,rankMeshTime]
    let X:=fun i a=>M (τ (i+1)) a-M (τ i) a
    let Y:=fun i a=>actualRankDriftIntegral S p a (τ i) (τ (i+1))+lineCylinderInterval true S G (τ i) (τ (i+1)) a
    have hX:∀i,MemLp (X i) 2 μ:=fun i=>(hL2 _).sub (hL2 _)
    have hYB:∀i a,|Y i a|≤K*(d:ℝ):=by
      intro i a
      have ht:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
      have H1:=actualRankDriftIntegral_bound S p hp a (τ i) (τ (i+1))
      have H2:=lineCylinderInterval_bound true S G C hC (τ i) (τ (i+1)) a
      rw [ht,NNReal.coe_add,add_sub_cancel_left] at H1 H2
      simp only [abs_of_nonneg (show 0≤(d:ℝ) from d.2)] at H1 H2
      unfold Y K
      rw [ht]
      exact (abs_add_le _ _).trans (by linarith)
    have hY:∀i,MemLp (Y i) 2 μ:=by
      intro i
      have hM:Measurable (Y i):=(actualRankDriftIntegral_measurable S p hp (τ i) (τ (i+1)) (hτ (Nat.le_succ i))).add (lineCylinderInterval_measurable true S G (τ i) (τ (i+1)) (hτ (Nat.le_succ i)))
      exact MemLp.of_bound hM.stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hYB i a)
    have HG:=genericGridSquareDriftError μ B (n+1) X Y hX hY (K*(d:ℝ)) e (mul_nonneg hK d.2) he (fun i=>Eventually.of_forall (hYB i))
    have hE: (∫a in B,∑i∈Finset.range (n+1),(X i a)^2∂μ)=E:=by
      have H:=asep1DRestrictedMartingaleGridEnergy (embeddedSupport S) μ M hM hL2 τ hτ (n+1) B (by rwa [he0])
      rw [he0,heT] at H
      exact H
    rw [hE] at HG
    have heq:(fun a=>∑i∈Finset.range (n+1),(X i a+Y i a)^2)=ᵐ[μ] actualRankCorrectedEndpointMesh S F s t n:=by
      filter_upwards [hI] with a ha
      unfold actualRankCorrectedEndpointMesh
      apply Finset.sum_congr rfl;intro i hi
      change (X i a+Y i a)^2=(actualRankCorrectedEndpoint S F (τ (i+1)) a-actualRankCorrectedEndpoint S F (τ i) a)^2
      rw [ha (τ i) (τ (i+1))]
      unfold X Y M G
      ring
    rw [integral_congr_ae heq.restrict] at HG
    exact HG
  have hE0:0≤E:=by
    let q:=fun i:ℕ=>if i=0 then s else t
    have hm:Monotone q:=by intro i j hij;unfold q;split_ifs <;> first | rfl | exact hst.le | omega
    have H:=asep1DRestrictedMartingaleGridEnergy (embeddedSupport S) μ M hM hL2 q hm 1 B (by simpa [q] using hB)
    simp [q] at H
    change (∫a in B,(M t a-M s a)^2∂μ)=E at H
    rw [←H]
    exact integral_nonneg (fun _=>sq_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e:=ε/(2*(E+1))
  have he:0<e:=div_pos hε (by linarith)
  have heE:e*E<ε/2:=by unfold e;rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith:0<2*(E+1))];nlinarith
  let U:=(1+e⁻¹)*(K^2)*((t:ℝ)-(s:ℝ))
  have hU:0≤U:=by unfold U;exact mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))
  filter_upwards [rankMeshWidth_small s t hst.le (ε/(2*(U+1))) (div_pos hε (by positivity))] with n hn
  rw [Real.dist_eq]
  apply (H n e he).trans_lt
  have h1:((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)=(t:ℝ)-(s:ℝ):=by
    have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
    simpa [NNReal.coe_sub hst.le] using H
  have h2:(1+e⁻¹)*((n+1:ℕ):ℝ)*(K*(rankMeshWidth s t n:ℝ))^2=U*(rankMeshWidth s t n:ℝ):=by unfold U;rw [←h1];ring
  rw [h2]
  have h3:(rankMeshWidth s t n:ℝ)*(2*(U+1))<ε:=(lt_div_iff₀ (by positivity:0<2*(U+1))).mp hn
  nlinarith [(rankMeshWidth s t n).2]
#print axioms actualRankCorrectedEndpointMesh_energy_limit
end
end ASEP1D
