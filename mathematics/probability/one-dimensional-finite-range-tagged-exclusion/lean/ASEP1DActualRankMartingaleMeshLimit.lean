import ASEP1DActualRankMartingaleMeshBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem square_difference_bound (x y B:ℝ) (hy:|y|≤B):
    |(x-y)^2-x^2|≤2*|x| *B+B^2:=by
  have he:(x-y)^2-x^2=-(2*x*y)+y^2:=by ring
  rw [he]
  calc
    _≤|-(2*x*y)|+|y^2|:=abs_add_le _ _
    _=2*|x| *|y|+y^2:=by rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg (sq_nonneg y)]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left hy (by positivity)) (sq_le_sq' ((neg_le_neg hy).trans (neg_abs_le _)) ((le_abs_self _).trans hy))
theorem actualRankMartingaleSquareMesh_limitAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      Tendsto (fun n=>actualRankMartingaleSquareMesh S p hp s t n a) atTop (𝓝 (actualRankJumpWeight S a s t (fun x=>x^2):ℝ)):=by
  filter_upwards [actualRankLocallyRegAE S hS ρ hρ hρ1 p hp,actualRankJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a hreg hfin hm
  let f:=actualOrderRank S a
  let J:Finset NNReal:=(hfin t).toFinset
  have hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J:=fun v hv hj=>Set.Finite.mem_toFinset _ |>.mpr ⟨hv,hj⟩
  have Hsq:=finiteJumpSet_mesh_transform_eventually f s t hst J hreg.1 hreg.2 hJ (fun x=>x^2) (by norm_num)
  let V:ℝ:=(actualRankJumpWeight S a s t abs:ℝ)
  let B:=rankDriftBound S p
  have hB:0≤B:=rankDriftBound_nonneg S p hp
  let C:=2*V*B+B^2*((t:ℝ)-(s:ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Hsq,rankMeshWidth_small s t hst (ε/(|C|+1)) (div_pos hε (by positivity))] with n hn hsmall
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  have H:=finiteJumpSet_mesh_abs_bound f t τ hτ (n+1) he.le J hreg.1 hreg.2 hJ
  rw [h0,he] at H
  let x:=fun i=>(f (τ (i+1)):ℝ)-(f (τ i):ℝ)
  let y:=fun i=>actualRankDriftIntegral S p a (τ i) (τ (i+1))
  have H':(∑i∈Finset.range (n+1),|x i|)≤V:=by
    unfold V actualRankJumpWeight
    rw [dif_pos (hfin t)]
    unfold x
    exact_mod_cast H
  have hV:0≤V:=(Finset.sum_nonneg fun i (_:i∈Finset.range (n+1))=>abs_nonneg (x i)).trans H'
  have hy:∀i,|y i|≤B*(d:ℝ):=by
    intro i;unfold y B
    have H1:=actualRankDriftIntegral_bound S p hp a (τ i) (τ (i+1))
    have hstep:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
    rw [hstep,NNReal.coe_add,add_sub_cancel_left] at H1
    rw [hstep]
    simpa only [abs_of_nonneg (show (0:ℝ)≤(d:ℝ) from d.2)] using H1
  have hM:∀i,actualRankMartingale S p hp (τ (i+1)) a-actualRankMartingale S p hp (τ i) a=x i-y i:=by
    intro i
    have H0:=actualRankDriftIntegral_add S p hp a 0 (τ i) (τ (i+1))
    unfold x y f;rw [hm _,hm _];push_cast;linarith
  have hsq:(∑i∈Finset.range (n+1),(x i)^2)=(actualRankJumpWeight S a s t (fun x=>x^2):ℝ):=by
    unfold actualRankJumpWeight;rw [dif_pos (hfin t)]
    unfold x
    exact_mod_cast hn
  have hd:((n+1:ℕ):ℝ)*(d:ℝ)=(t:ℝ)-(s:ℝ):=by
    have E:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
    simpa [d,NNReal.coe_sub hst] using E
  rw [Real.dist_eq,←hsq]
  unfold actualRankMartingaleSquareMesh
  change |(∑i∈Finset.range (n+1),(actualRankMartingale S p hp (τ (i+1)) a-actualRankMartingale S p hp (τ i) a)^2)-(∑i∈Finset.range (n+1),(x i)^2)|<ε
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
    _≤C*(d:ℝ):=by
      unfold C
      calc
        _≤2*V*B*(d:ℝ)+B^2*((t:ℝ)-(s:ℝ))*(d:ℝ):=by gcongr
        _=_:=by ring
    _<ε:=by
      have hh: (d:ℝ)*(|C|+1)<ε:=(lt_div_iff₀ (by positivity : 0 < |C|+1)).mp hsmall
      calc
        _=(d:ℝ)*C:=mul_comm _ _
        _≤(d:ℝ)*(|C|+1):=mul_le_mul_of_nonneg_left ((le_abs_self C).trans (by linarith)) d.2
        _<ε:=hh
#print axioms square_difference_bound
#print axioms actualRankMartingaleSquareMesh_limitAE
end
end ASEP1D
