import ASEP1DRestrictedMartingaleGridEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem sum_square_le_absSum_square (f:ℕ→ℝ) (n:ℕ):
    (∑i∈Finset.range n,(f i)^2)≤(∑i∈Finset.range n,|f i|)^2:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h0:0≤∑i∈Finset.range n,|f i|:=Finset.sum_nonneg fun _ _=>abs_nonneg _
    have h1:=mul_nonneg h0 (abs_nonneg (f n))
    have h2:=sq_abs (f n)
    nlinarith
def actualRankMartingaleSquareMesh (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s t:NNReal) (n:ℕ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),(actualRankMartingale S p hp (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-
    actualRankMartingale S p hp (rankMeshTime s (rankMeshWidth s t n) i) a)^2
theorem actualRankMartingaleSquareMesh_integrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (n:ℕ):
    Integrable (actualRankMartingaleSquareMesh S p hp s t n) (pathLaw S ρ hρ hρ1 p hp):=by
  unfold actualRankMartingaleSquareMesh
  apply integrable_finset_sum;intro i _
  have H:MemLp (fun a=>actualRankMartingale S p hp (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-
      actualRankMartingale S p hp (rankMeshTime s (rankMeshWidth s t n) i) a) 2 (pathLaw S ρ hρ hρ1 p hp):=
    (actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos _).sub (actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos _)
  exact (memLp_two_iff_integrable_sq H.aestronglyMeasurable).mp H
theorem actualRankMartingaleSquareMesh_boundAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀n,‖actualRankMartingaleSquareMesh S p hp s t n a‖≤
      ((actualRankJumpWeight S a s t abs:ℝ)+rankDriftBound S p*((t:ℝ)-(s:ℝ)))^2:=by
  filter_upwards [actualRankLocallyRegAE S hS ρ hρ hρ1 p hp,actualRankJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a hreg hfin hm
  intro n
  let f:=actualOrderRank S a
  let J:Finset NNReal:=(hfin t).toFinset
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  have hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J:=fun v hv hj=>Set.Finite.mem_toFinset _ |>.mpr ⟨hv,hj⟩
  have H:=finiteJumpSet_mesh_abs_bound f t τ hτ (n+1) he.le J hreg.1 hreg.2 hJ
  rw [h0,he] at H
  have H':(∑i∈Finset.range (n+1),|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|)≤(actualRankJumpWeight S a s t abs:ℝ):=by
    unfold actualRankJumpWeight
    rw [dif_pos (hfin t)]
    exact_mod_cast H
  let g:=fun i=>actualRankMartingale S p hp (τ (i+1)) a-actualRankMartingale S p hp (τ i) a
  have hg:∀i,|g i|≤|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|+rankDriftBound S p*(d:ℝ):=by
    intro i
    have H0:=actualRankDriftIntegral_add S p hp a 0 (τ i) (τ (i+1))
    have H1:=actualRankDriftIntegral_bound S p hp a (τ i) (τ (i+1))
    have hstep:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
    rw [hstep,NNReal.coe_add,add_sub_cancel_left] at H1
    have H1':|actualRankDriftIntegral S p a (τ i) (τ (i+1))|≤rankDriftBound S p*(d:ℝ):=by
      rw [hstep];simpa only [abs_of_nonneg (show (0:ℝ)≤(d:ℝ) from d.2)] using H1
    have H2:g i=(f (τ (i+1)):ℝ)-(f (τ i):ℝ)-actualRankDriftIntegral S p a (τ i) (τ (i+1)):=by
      unfold g f;rw [hm _,hm _];push_cast;linarith
    rw [H2]
    exact (abs_sub _ _).trans (add_le_add_left H1' _)
  have hd:((n+1:ℕ):ℝ)*(d:ℝ)=(t:ℝ)-(s:ℝ):=by
    have E:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
    simpa [d,NNReal.coe_sub hst] using E
  have ha:(∑i∈Finset.range (n+1),|g i|)≤(actualRankJumpWeight S a s t abs:ℝ)+rankDriftBound S p*((t:ℝ)-(s:ℝ)):=by
    calc
      _≤∑i∈Finset.range (n+1),(|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|+rankDriftBound S p*(d:ℝ)):=Finset.sum_le_sum fun i _=>hg i
      _=(∑i∈Finset.range (n+1),|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|)+rankDriftBound S p*((t:ℝ)-(s:ℝ)):=by rw [Finset.sum_add_distrib];simp [nsmul_eq_mul,←hd];ring
      _≤_:=add_le_add_right H' _
  change ‖∑i∈Finset.range (n+1),(g i)^2‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  exact (sum_square_le_absSum_square g (n+1)).trans (sq_le_sq' (by linarith [Finset.sum_nonneg (fun i (_:i∈Finset.range (n+1))=>abs_nonneg (g i))]) ha)
#print axioms sum_square_le_absSum_square
#print axioms actualRankMartingaleSquareMesh_integrable
#print axioms actualRankMartingaleSquareMesh_boundAE
end
end ASEP1D
