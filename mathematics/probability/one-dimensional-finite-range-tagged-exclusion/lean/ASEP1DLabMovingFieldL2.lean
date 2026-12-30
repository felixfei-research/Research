import ASEP1DLabMovingFieldMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labMovingFieldMesh_limitAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:NNReal→ℤ→ℤ→ℝ) (hq:∀s u,u∉D→∀z,q s u z=0) (J:ℝ) (hJ:0≤J) (hB:∀s u z,|q s u z|≤J) (hQ:∀u z,Measurable (fun v:NNReal=>q v u z))
    (K:ℝ) (hK:0≤K) (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (T t:NNReal) (ht:t≤T):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      Tendsto (fun n=>labMovingFieldMesh S D p q T n t a) atTop (𝓝 (labMovingFieldMartingale S D p q t a)):=by
  filter_upwards [labMovingFieldMartingale_meshErrorAE S D hS ρ hρ hρ1 p hp q hq J hJ hB hQ K hK hLip T] with a ha
  let B:=K*labFieldCount S D a T+labFieldRateBound S D p K*(T:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [rankMeshWidth_small 0 T (zero_le _) (ε/(|B|+1)) (div_pos hε (by positivity))] with n hn
  rw [Real.dist_eq,abs_sub_comm]
  apply (ha n t ht).trans_lt
  change (rankMeshWidth 0 T n:ℝ)*B<ε
  have H:= (lt_div_iff₀ (by positivity:0 < |B|+1)).mp hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (NNReal.coe_nonneg _)) H
theorem labMovingFieldMesh_terminalBound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:NNReal→ℤ→ℤ→ℝ) (hq:∀s u,u∉D→∀z,q s u z=0) (J:ℝ) (hJ:0≤J) (hB:∀s u z,|q s u z|≤J)
    (A:ℝ) (hA:∀t,labFieldSquareRateBound S D p (q t)≤A) (T:NNReal) (n:ℕ):
    (∫a,(labMovingFieldMesh S D p q T n T a)^2∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)*A:=by
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have H:=labFieldPieceMartingale_terminalBound S D hS ρ hρ hρ1 p hp hpos (fun i=>q (τ i)) (fun i=>hq (τ i)) (fun _=>J) (fun _=>hJ) (fun i=>hB (τ i)) τ hτ (n+1)
  rw [hT] at H
  apply H.trans
  unfold labFieldPieceEnergy
  calc
    _≤∑i∈Finset.range (n+1),((τ (i+1):ℝ)-(τ i:ℝ))*A:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hA (τ i)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ _))))
    _=_:=by rw [←Finset.sum_mul,Finset.sum_range_sub (fun i=>(τ i:ℝ)) (n+1),hT,h0,NNReal.coe_zero,sub_zero]
theorem labMovingFieldMartingale_terminalL2 (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:NNReal→ℤ→ℤ→ℝ) (hq:∀s u,u∉D→∀z,q s u z=0) (J:ℝ) (hJ:0≤J) (hB:∀s u z,|q s u z|≤J) (hQ:∀u z,Measurable (fun v:NNReal=>q v u z))
    (K:ℝ) (hK:0≤K) (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (A:ℝ) (hA:∀t,labFieldSquareRateBound S D p (q t)≤A) (T:NNReal):
    MemLp (labMovingFieldMartingale S D p q T) 2 (pathLaw S ρ hρ hρ1 p hp)∧
      (∫a,(labMovingFieldMartingale S D p q T a)^2∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)*A:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun n=>labMovingFieldMesh S D p q T n T
  let g:=labMovingFieldMartingale S D p q T
  have hL(n:ℕ):MemLp (f n) 2 μ:=by
    unfold f labMovingFieldMesh labFieldPieceMartingale
    apply markedPieceMartingale_memLp2
    intro i t
    exact labFieldMartingale_memLp2 S D hS ρ hρ hρ1 p hp hpos _ (hq _) J hJ (hB _) _
  have hM(n:ℕ):Measurable (f n):=by
    unfold f labMovingFieldMesh labFieldPieceMartingale
    exact ((markedPieceMartingale_adapted (embeddedSupport S) _ (fun i t=> (labFieldMartingale_natural S D hS ρ hρ hρ1 p hp hpos _ (hq _) J hJ (hB _)).1 t) _ _ _).mono (asepFiniteRangeMarkedNaturalPastLE _ _)).measurable
  have hI(n:ℕ):Integrable (fun a=>(f n a)^2) μ:=(memLp_two_iff_integrable_sq (hL n).aestronglyMeasurable).mp (hL n)
  have hlim:=labMovingFieldMesh_limitAE S D hS ρ hρ hρ1 p hp q hq J hJ hB hQ K hK hLip T T le_rfl
  have hg:AEStronglyMeasurable g μ:=aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hL n).aestronglyMeasurable) hlim
  have hBn:∀n,(∫⁻a,ENNReal.ofReal ((f n a)^2)∂μ)≤ENNReal.ofReal ((T:ℝ)*A):=by
    intro n
    rw [←ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (labMovingFieldMesh_terminalBound S D hS ρ hρ hρ1 p hp hpos q hq J hJ hB A hA T n)
  have hfat:(∫⁻a,ENNReal.ofReal ((g a)^2)∂μ)≤ENNReal.ofReal ((T:ℝ)*A):=by
    have heq:(fun a=>ENNReal.ofReal ((g a)^2))=ᵐ[μ](fun a=>liminf (fun n=>ENNReal.ofReal ((f n a)^2)) atTop):=by
      filter_upwards [hlim] with a ha
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (ha.pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae heq]
    exact (lintegral_liminf_le (fun n=>ENNReal.measurable_ofReal.comp ((hM n).pow_const 2))).trans (liminf_le_of_frequently_le (Eventually.of_forall hBn).frequently)
  have hgI:Integrable (fun a=>(g a)^2) μ:=(lintegral_ofReal_ne_top_iff_integrable (hg.pow 2) (Eventually.of_forall fun _=>sq_nonneg _)).mp (ne_of_lt (hfat.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨(memLp_two_iff_integrable_sq hg).mpr hgI,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hgI (Eventually.of_forall fun _=>sq_nonneg _)] at hfat
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) ((labFieldSquareRateBound_nonneg S D p hp _).trans (hA 0)))).mp hfat
#print axioms labMovingFieldMesh_limitAE
#print axioms labMovingFieldMesh_terminalBound
#print axioms labMovingFieldMartingale_terminalL2
end
end ASEP1D
