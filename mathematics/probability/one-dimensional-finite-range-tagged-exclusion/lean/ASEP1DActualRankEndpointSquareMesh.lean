import ASEP1DRankStepErrorMeshL1
import ASEP1DActualRankMartingaleMeshLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
def actualRankEndpointSquareMesh (S:Finset ℤ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),(actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) i) a)^2
theorem actualRankAdapted_memLp (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal):MemLp (actualRankAdapted S t) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  rcases eq_or_lt_of_le (zero_le t) with h|h
  · subst t
    apply (memLp_congr_ae _).mpr (MemLp.zero (p:=2))
    filter_upwards [actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    rw [ha 0,sub_self];norm_num
  · apply (memLp_congr_ae _).mpr (actualRankIncrement_meshL1 S hS ρ hρ hρ1 p hp hpos 0 t h).1
    filter_upwards [actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    exact ha t
theorem actualRankEndpointSquareMesh_integrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (n:ℕ):Integrable (actualRankEndpointSquareMesh S s t n) (pathLaw S ρ hρ hρ1 p hp):=by
  unfold actualRankEndpointSquareMesh
  apply integrable_finset_sum;intro i hi
  have H:MemLp (fun a=>actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) i) a) 2 _ :=
    (actualRankAdapted_memLp S hS ρ hρ hρ1 p hp hpos _).sub (actualRankAdapted_memLp S hS ρ hρ hρ1 p hp hpos _)
  exact (memLp_two_iff_integrable_sq H.aestronglyMeasurable).mp H
theorem actualRankEndpointSquareMesh_AE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀ᶠn:ℕ in atTop,actualRankEndpointSquareMesh S s t n a=(actualRankJumpWeight S a s t (fun x=>x^2):ℝ))∧
      ∀n,|actualRankEndpointSquareMesh S s t n a|≤(actualRankJumpWeight S a s t abs:ℝ)^2:=by
  filter_upwards [actualRankLocallyRegAE S hS ρ hρ hρ1 p hp,actualRankJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a hreg hfin hA
  let f:=actualOrderRank S a
  let J:Finset NNReal:=(hfin t).toFinset
  have hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J:=fun v hv hj=>Set.Finite.mem_toFinset _ |>.mpr ⟨hv,hj⟩
  have Hsq:=finiteJumpSet_mesh_transform_eventually f s t hst J hreg.1 hreg.2 hJ (fun x=>x^2) (by norm_num)
  have hE:∀n,actualRankEndpointSquareMesh S s t n a=∑i∈Finset.range (n+1),((f (rankMeshTime s (rankMeshWidth s t n) (i+1)):ℝ)-(f (rankMeshTime s (rankMeshWidth s t n) i):ℝ))^2:=by
    intro n;unfold actualRankEndpointSquareMesh
    apply Finset.sum_congr rfl;intro i hi
    rw [hA _,hA _];push_cast;unfold f;ring
  constructor
  · filter_upwards [Hsq] with n hn
    rw [hE,actualRankJumpWeight,dif_pos (hfin t)]
    exact_mod_cast hn
  · intro n
    let τ:=rankMeshTime s (rankMeshWidth s t n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    have he:τ (n+1)=t:=rankMeshTime_end s t hst n
    have h0:τ 0=s:=by simp [τ,rankMeshTime]
    have H:=finiteJumpSet_mesh_abs_bound f t τ hτ (n+1) he.le J hreg.1 hreg.2 hJ
    rw [h0,he] at H
    have HV:(∑i∈Finset.range (n+1),|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|)≤(actualRankJumpWeight S a s t abs:ℝ):=by
      unfold actualRankJumpWeight;rw [dif_pos (hfin t)];exact_mod_cast H
    rw [hE,abs_of_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
    change (∑i∈Finset.range (n+1),((f (τ (i+1)):ℝ)-(f (τ i):ℝ))^2)≤_
    calc
      _=∑i∈Finset.range (n+1),|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|^2:=by simp_rw [sq_abs]
      _≤(∑i∈Finset.range (n+1),|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|)^2:=Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _=>abs_nonneg _)
      _≤_:=sq_le_sq' (by linarith [Finset.sum_nonneg (s:=Finset.range (n+1)) (fun i _=>abs_nonneg ((f (τ (i+1)):ℝ)-(f (τ i):ℝ)))]) HV
theorem actualRankEndpointSquareMesh_integral_limit (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun n=>∫a in B,actualRankEndpointSquareMesh S s t n a∂pathLaw S ρ hρ hρ1 p hp) atTop
      (𝓝 (∫a in B,(actualRankJumpWeight S a s t (fun x=>x^2):ℝ)∂pathLaw S ρ hρ hρ1 p hp)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let V:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>(actualRankJumpWeight S a s t abs:ℝ)
  have hL:=actualRankVariation_L2 S hS ρ hρ hρ1 p hp hpos s t hst
  have hI:Integrable (fun a=>(V a)^2) μ:=(memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  have H:=actualRankEndpointSquareMesh_AE S hS ρ hρ hρ1 p hp s t hst.le
  exact tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>(V a)^2)
    (fun n=>(actualRankEndpointSquareMesh_integrable S hS ρ hρ hρ1 p hp hpos s t n).integrableOn.aestronglyMeasurable) hI.integrableOn
    (fun n=>ae_restrict_of_ae (H.mono fun a ha=>by rw [Real.norm_eq_abs];exact ha.2 n))
    (ae_restrict_of_ae (H.mono fun a ha=>tendsto_const_nhds.congr' (ha.1.mono fun n hn=>hn.symm)))
#print axioms actualRankAdapted_memLp
#print axioms actualRankEndpointSquareMesh_integrable
#print axioms actualRankEndpointSquareMesh_AE
#print axioms actualRankEndpointSquareMesh_integral_limit
end
end ASEP1D
