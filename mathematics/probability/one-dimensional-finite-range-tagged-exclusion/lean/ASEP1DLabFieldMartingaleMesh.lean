import ASEP1DLabFieldSquareGrid
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def labFieldMartingaleSquareMesh (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  ∑i∈Finset.range (n+1),(labFieldMartingale S D p q (τ (i+1)) a-labFieldMartingale S D p q (τ i) a)^2
theorem labFieldMartingale_incrementAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→labFieldMartingale S D p q t a-labFieldMartingale S D p q s a=
      labFieldJumpTotal S D q a s t-∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal):=by
  filter_upwards [labFieldMartingale_exactAE S D hS ρ hρ hρ1 p hp q hq C hC hBq,labFieldJumpTotal_addAE S D hS ρ hρ hρ1 p hp q] with a hm ha
  intro s t hst
  rw [hm t,hm s]
  let f:=fun v:ℝ=>labFieldRate S D p q (actualLabOccupation S a v.toNNReal)
  have hF(r u:NNReal):IntervalIntegrable f volume (r:ℝ) (u:ℝ):=labActualInterval_integrable S (labFieldRate S D p q) (labFieldRate_measurable S D p q) (labFieldRateBound S D p C) (labFieldRate_bound S D D p hp q hq C hC hBq) a r u
  have HI:=intervalIntegral.integral_add_adjacent_intervals (hF 0 s) (hF s t)
  simp only [NNReal.coe_zero] at HI
  change labFieldJumpTotal S D q a 0 t-(∫v in (0:ℝ)..(t:ℝ),f v)-(labFieldJumpTotal S D q a 0 s-(∫v in (0:ℝ)..(s:ℝ),f v))=labFieldJumpTotal S D q a s t-(∫v in (s:ℝ)..(t:ℝ),f v)
  linarith only [HI,ha 0 s t (zero_le _) hst]
theorem labFieldMartingaleSquareMesh_limitAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      Tendsto (fun n=>labFieldMartingaleSquareMesh S D p q s t n a) atTop (𝓝 (labFieldJumpTotal S D (fun u z=>(q u z)^2) a s t)):=by
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,labFieldMartingale_incrementAE S D hS ρ hρ hρ1 p hp q hq C hC hBq] with a hf0 hm
  have hf:=hf0 D
  have Hsq:=labFieldTotal_gridSquare_eventually S D q a hf s t hst
  let V:=C*labFieldCount S D a t
  let B:=labFieldRateBound S D p C
  have hB:0≤B:=labFieldRateBound_nonneg S D p hp C hC
  let K:=2*V*B+B^2*((t:ℝ)-(s:ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Hsq,rankMeshWidth_small s t hst (ε/(|K|+1)) (div_pos hε (by positivity))] with n hn hsmall
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  let x:=fun i=>labFieldJumpTotal S D q a (τ i) (τ (i+1))
  let y:=fun i=>∫v in (τ i:ℝ)..(τ (i+1):ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal)
  have H':(∑i∈Finset.range (n+1),|x i|)≤V:=by
    have H:=labFieldTotal_gridAbsBound S D q C hC hBq a hf τ hτ (n+1)
    rw [he] at H
    exact H
  have hy:∀i,|y i|≤B*(d:ℝ):=by
    intro i
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(τ i:ℝ)) (b:=(τ (i+1):ℝ)) (C:=B) (f:=fun v=>labFieldRate S D p q (actualLabOccupation S a v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact labFieldRate_bound S D D p hp q hq C hC hBq _)
    have hstep:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
    rw [hstep,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg d)] at H
    rw [Real.norm_eq_abs] at H
    unfold y
    rw [hstep,NNReal.coe_add]
    exact H
  have hM:∀i,labFieldMartingale S D p q (τ (i+1)) a-labFieldMartingale S D p q (τ i) a=x i-y i:=fun i=>hm _ _ (hτ (Nat.le_succ _))
  have hsq:(∑i∈Finset.range (n+1),(x i)^2)=labFieldJumpTotal S D (fun u z=>(q u z)^2) a s t:=hn
  have hd:((n+1:ℕ):ℝ)*(d:ℝ)=(t:ℝ)-(s:ℝ):=by
    have E:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
    simpa [d,NNReal.coe_sub hst] using E
  rw [Real.dist_eq,←hsq]
  unfold labFieldMartingaleSquareMesh
  change |(∑i∈Finset.range (n+1),(labFieldMartingale S D p q (τ (i+1)) a-labFieldMartingale S D p q (τ i) a)^2)-(∑i∈Finset.range (n+1),(x i)^2)|<ε
  simp_rw [hM]
  rw [←Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  calc
    _≤∑i∈Finset.range (n+1),(2*|x i| *(B*(d:ℝ))+(B*(d:ℝ))^2):=Finset.sum_le_sum fun i _=>square_difference_bound _ _ _ (hy i)
    _=2*(∑i∈Finset.range (n+1),|x i|)*B*(d:ℝ)+B^2*((t:ℝ)-(s:ℝ))*(d:ℝ):=by
      simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [←hd]
      ring_nf
      congr 1
      apply Finset.sum_congr rfl; intro i hi; ring
    _≤K*(d:ℝ):=by
      unfold K
      calc
        _≤2*V*B*(d:ℝ)+B^2*((t:ℝ)-(s:ℝ))*(d:ℝ):=by gcongr
        _=_:=by ring
    _<ε:=by
      have hh: (d:ℝ)*(|K|+1)<ε:=(lt_div_iff₀ (by positivity : 0 < |K|+1)).mp hsmall
      calc
        _=(d:ℝ)*K:=mul_comm _ _
        _≤(d:ℝ)*(|K|+1):=mul_le_mul_of_nonneg_left ((le_abs_self K).trans (by linarith)) d.2
        _<ε:=hh
#print axioms labFieldMartingale_incrementAE
#print axioms labFieldMartingaleSquareMesh_limitAE
end
end ASEP1D
