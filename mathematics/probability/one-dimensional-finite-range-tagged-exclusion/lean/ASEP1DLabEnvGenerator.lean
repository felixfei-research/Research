import ASEP1DLabInitialBernoulli
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def labEnvGenerator (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),(F (labArrowUpdate η u z)-F η)
theorem labEnvGenerator_cutoff (S:Finset ℤ) (p:ℤ→ℝ) (R L K:ℤ) (hR:0≤R) (hL:∀z∈S,|z|≤L) (hK:R+L≤K)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (η:ℤ→Bool):
    labEnvGenerator S p R L F η=∑z∈S,p z*∑u∈Finset.Icc (-K) K,(F (labArrowUpdate η u z)-F η):=by
  unfold labEnvGenerator
  apply Finset.sum_congr rfl;intro z hz
  congr 1
  apply Finset.sum_subset
  · intro x hx;rw [Finset.mem_Icc] at hx ⊢;omega
  · intro u hu hnot
    have h: R+L< |u|:=by
      rw [Finset.mem_Icc] at hnot
      by_cases hu':0≤u
      · rw [abs_of_nonneg hu'];omega
      · rw [abs_of_nonpos (by omega:u≤0)];omega
    have he:F (labArrowUpdate η u z)=F η:=by
      unfold labArrowUpdate;split_ifs
      · exact labJumpIncrement_far R L u z (hL z hz) h F hF η
      · rfl
    rw [he,sub_self]
theorem labEnvGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (F:(ℤ→Bool)→ℝ) (M:ℝ) (hM:∀η,|F η|≤M) (η:ℤ→Bool):
    |labEnvGenerator S p R L F η|≤(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*M):=by
  unfold labEnvGenerator
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑z∈S,p z*((2*((R+L:ℤ):ℝ)+1)*(2*M)):=by
      apply Finset.sum_le_sum;intro z hz
      rw [abs_mul,abs_of_nonneg (hp z)]
      apply mul_le_mul_of_nonneg_left _ (hp z)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑u∈Finset.Icc (-(R+L)) (R+L),2*M:=Finset.sum_le_sum fun u _=>(abs_sub _ _).trans (by linarith [hM (labArrowUpdate η u z),hM η])
        _=_:=by
          rw [Finset.sum_const,nsmul_eq_mul,Int.card_Icc]
          have hh:0≤R+L+1- -(R+L):=by omega
          rw [show R+L+1- -(R+L)=2*(R+L)+1 by ring]
          have H:((2*(R+L)+1).toNat:ℤ)=2*(R+L)+1:=Int.toNat_of_nonneg (by omega)
          rw [←Int.cast_natCast, H]
          push_cast;ring
    _=_:=by rw [←Finset.sum_mul];ring
theorem labEnvGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (labEnvGenerator S p R L F):=by
  unfold labEnvGenerator
  apply Finset.measurable_sum;intro z hz
  apply Measurable.const_mul
  apply Finset.measurable_sum;intro u hu
  exact (hF.comp (labArrowUpdate_measurable u z)).sub hF

theorem labTransformedGenerator_id (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (R L:ℤ) (η:ℤ→Bool):
    labTransformedGenerator S p F id R L η=labEnvGenerator S p R L F η:=by
  unfold labTransformedGenerator labEnvGenerator
  simp only [id_eq,←Finset.mul_sum]
  let g:=fun z:Site=>p z.1*(∑u∈Finset.Icc (-(R+L)) (R+L),(F (labArrowUpdate η u z.1)-F η))
  change (∑i:{z:Site//z∈embeddedSupport S},g i.val)=_
  rw [Finset.sum_coe_sort (embeddedSupport S) g,embeddedSupport,Finset.sum_map]
  rfl
theorem labEnvGenerator_support (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):
    labPhysicalSupport (R+2*L) (labEnvGenerator S p R L F):=by
  intro η ξ h
  have he:F η=F ξ:=hF _ _ fun x hx=>h x (by omega)
  unfold labEnvGenerator
  apply Finset.sum_congr rfl;intro z hz
  congr 1
  apply Finset.sum_congr rfl;intro u hu
  rw [he]
  congr 1
  apply hF;intro x hx
  have hU:|u|≤R+L:=by rw [Finset.mem_Icc,←abs_le] at hu;exact hu
  have hV:|u+z|≤R+2*L:=(abs_add_le _ _).trans (by linarith [hZ z hz])
  have hg1:η u=ξ u:=h u (by omega)
  have hg2:η (u+z)=ξ (u+z):=h _ hV
  have hg:(η u=true∧η (u+z)=false)↔(ξ u=true∧ξ (u+z)=false):=by rw [hg1,hg2]
  unfold labArrowUpdate
  by_cases H:η u=true∧η (u+z)=false
  · rw [if_pos H,if_pos (hg.mp H)]
    unfold ordinaryJump
    rw [h x (by omega)]
  · rw [if_neg H,if_neg (not_congr hg |>.mp H)]
    exact h x (by omega)
#print axioms labEnvGenerator_cutoff
#print axioms labEnvGenerator_bound
#print axioms labEnvGenerator_measurable
#print axioms labTransformedGenerator_id
#print axioms labEnvGenerator_support
end
end ASEP1D
