import ASEP1DLabFieldMartingaleMesh
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem labFieldMartingaleSquareMesh_domAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (s t:NNReal) (hst:s≤t) (n:ℕ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,‖labFieldMartingaleSquareMesh S D p q s t n a‖≤
      2*C^2*(labFieldCount S D a t)^2+2*(labFieldRateBound S D p C)^2*((t:ℝ)-(s:ℝ))^2:=by
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,labFieldMartingale_incrementAE S D hS ρ hρ hρ1 p hp q hq C hC hBq] with a hf0 hm
  have hf:=hf0 D
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have hT:τ (n+1)=t:=rankMeshTime_end s t hst n
  let x:=fun i=>labFieldJumpTotal S D q a (τ i) (τ (i+1))
  let y:=fun i=>∫v in (τ i:ℝ)..(τ (i+1):ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal)
  let B:=labFieldRateBound S D p C
  have hB:0≤B:=labFieldRateBound_nonneg S D p hp C hC
  have hx:(∑i∈Finset.range (n+1),|x i|)≤C*labFieldCount S D a t:=by
    have H:=labFieldTotal_gridAbsBound S D q C hC hBq a hf τ hτ (n+1)
    rw [hT] at H
    exact H
  have hy(i:ℕ):|y i|≤B*((τ (i+1):ℝ)-(τ i:ℝ)):=by
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(τ i:ℝ)) (b:=(τ (i+1):ℝ)) (C:=B) (f:=fun v=>labFieldRate S D p q (actualLabOccupation S a v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact labFieldRate_bound S D D p hp q hq C hC hBq _)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ _))))] at H
    exact H
  have hySum:(∑i∈Finset.range (n+1),|y i|)≤B*((t:ℝ)-(s:ℝ)):=by
    refine (Finset.sum_le_sum (fun i _=>hy i)).trans_eq ?_
    rw [←Finset.mul_sum,Finset.sum_range_sub (fun i=>(τ i:ℝ)) (n+1),hT]
    simp [τ,rankMeshTime]
  have hM(i:ℕ):labFieldMartingale S D p q (τ (i+1)) a-labFieldMartingale S D p q (τ i) a=x i-y i:=hm _ _ (hτ (Nat.le_succ _))
  have hSq (f:ℕ→ℝ):(∑i∈Finset.range (n+1),(f i)^2)≤(∑i∈Finset.range (n+1),|f i|)^2:=by
    have he:(∑i∈Finset.range (n+1),(f i)^2)=(∑i∈Finset.range (n+1),|f i|^2):=Finset.sum_congr rfl fun i _=>(sq_abs _).symm
    rw [he,show (∑i∈Finset.range (n+1),|f i|)^2=(∑i∈Finset.range (n+1),|f i|)*(∑i∈Finset.range (n+1),|f i|) by ring,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun j=>|f j|) (fun j _=>abs_nonneg _) hi) (abs_nonneg _)
  have hxs:(∑i∈Finset.range (n+1),(x i)^2)≤(C*labFieldCount S D a t)^2:=(hSq x).trans ((sq_le_sq₀ (Finset.sum_nonneg fun _ _=>abs_nonneg _) ((Finset.sum_nonneg fun _ _=>abs_nonneg _).trans hx)).mpr hx)
  have hys:(∑i∈Finset.range (n+1),(y i)^2)≤(B*((t:ℝ)-(s:ℝ)))^2:=(hSq y).trans ((sq_le_sq₀ (Finset.sum_nonneg fun _ _=>abs_nonneg _) ((Finset.sum_nonneg fun _ _=>abs_nonneg _).trans hySum)).mpr hySum)
  unfold labFieldMartingaleSquareMesh
  change ‖∑i∈Finset.range (n+1),(labFieldMartingale S D p q (τ (i+1)) a-labFieldMartingale S D p q (τ i) a)^2‖≤_
  simp_rw [hM]
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg _)]
  calc
    _≤∑i∈Finset.range (n+1),(2*(x i)^2+2*(y i)^2):=Finset.sum_le_sum fun i _=>by nlinarith [sq_nonneg (x i+y i)]
    _=2*(∑i∈Finset.range (n+1),(x i)^2)+2*(∑i∈Finset.range (n+1),(y i)^2):=by rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _≤2*(C*labFieldCount S D a t)^2+2*(B*((t:ℝ)-(s:ℝ)))^2:=by linarith
    _=_:=by unfold B;ring
theorem labFieldMartingale_incrementEnergy (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,(labFieldMartingale S D p q t a-labFieldMartingale S D p q s a)^2∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p (fun u z=>(q u z)^2) (actualLabOccupation S a v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=labFieldMartingale S D p q
  have hM:=labFieldMartingale_natural S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq
  have hL:=labFieldMartingale_memLp2 S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq
  have hDom:Integrable (fun a=>2*C^2*(labFieldCount S D a t)^2+2*(labFieldRateBound S D p C)^2*((t:ℝ)-(s:ℝ))^2) μ:=
    ((labFieldCount_squareIntegrable S D hS ρ hρ hρ1 p hp hpos t).const_mul _).add (integrable_const _)
  have hmeas(n:ℕ):Integrable (labFieldMartingaleSquareMesh S D p q s t n) μ:=by
    unfold labFieldMartingaleSquareMesh
    apply integrable_finset_sum
    intro i hi
    have H:MemLp (fun a=>M (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-M (rankMeshTime s (rankMeshWidth s t n) i) a) 2 μ:=(hL _).sub (hL _)
    exact (memLp_two_iff_integrable_sq H.aestronglyMeasurable).mp H
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>2*C^2*(labFieldCount S D a t)^2+2*(labFieldRateBound S D p C)^2*((t:ℝ)-(s:ℝ))^2)
    (fun n=>(hmeas n).integrableOn.aestronglyMeasurable) hDom.integrableOn (fun n=>ae_restrict_of_ae (labFieldMartingaleSquareMesh_domAE S D hS ρ hρ hρ1 p hp q hq C hC hBq s t hst n))
    (ae_restrict_of_ae (labFieldMartingaleSquareMesh_limitAE S D hS ρ hρ hρ1 p hp q hq C hC hBq s t hst))
  let X:=∫a in B,(M t a-M s a)^2∂μ
  have hX(n:ℕ):(∫a in B,labFieldMartingaleSquareMesh S D p q s t n a∂μ)=X:=by
    let τ:=rankMeshTime s (rankMeshWidth s t n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    have hT:τ (n+1)=t:=rankMeshTime_end s t hst n
    have h0:τ 0=s:=by simp [τ,rankMeshTime]
    have hB':@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) (τ 0)) B:=h0 ▸ hB
    have H:=asep1DRestrictedMartingaleGridEnergy (embeddedSupport S) μ M hM hL τ hτ (n+1) B hB'
    rw [hT,h0] at H
    exact H.trans (asep1DRestrictedMartingaleIncrementSquare (embeddedSupport S) μ M hM hL s t hst B hB).symm
  have HX:Tendsto (fun n:ℕ=>∫a in B,labFieldMartingaleSquareMesh S D p q s t n a∂μ) atTop (𝓝 X):=tendsto_const_nhds.congr (fun n=>(hX n).symm)
  have E:=tendsto_nhds_unique HX H
  have hq2:∀u∉D,∀z,(q u z)^2=0:=by intro u hu z;rw [hq u hu,zero_pow (by norm_num)]
  have hB2:∀u z,|(q u z)^2|≤C^2:=by
    intro u z
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs (q u z)]
    exact (sq_le_sq₀ (abs_nonneg _) hC).mpr (hBq u z)
  exact E.trans (labFieldJumpTotal_compensation S D hS ρ hρ hρ1 p hp hpos (fun u z=>(q u z)^2) hq2 (C^2) (sq_nonneg _) hB2 s t hst B hB).2
#print axioms labFieldMartingaleSquareMesh_domAE
#print axioms labFieldMartingale_incrementEnergy
end
end ASEP1D
