import ASEP1DOrderArrowCylinderStationarity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def orderPhysicalSupport (R:ℤ) (F:(ℤ→Bool)→ℝ):Prop:=
  ∀η ξ:ℤ→Bool,(∀x:ℤ,|x|≤R→palmOccupation η x=palmOccupation ξ x)→F η=F ξ
def orderPhysicalWindow (R:ℤ):Finset ℤ:=(Finset.Icc (-R) R).image squeeze
theorem orderPhysicalSupport_cylinder (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    orderCylinderSupport (orderPhysicalWindow R) F:=by
  intro η ξ h
  apply hF
  intro x hx
  by_cases h0:x=0
  · subst x;simp [palmOccupation]
  · unfold palmOccupation
    rw [if_neg h0,if_neg h0,h _ (Finset.mem_image.mpr ⟨x,by rw [Finset.mem_Icc,←abs_le];exact hx,rfl⟩)]
theorem orderArrowUpdate_farPhysical (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F)
    (hR:0≤R) (η:ℤ→Bool) (u z:ℤ) (hfar:R+|z|< |u|):
    F (orderArrowUpdate η u z)=F η:=by
  apply hF;intro x hx
  by_cases h0:x=0
  · subst x;simp [palmOccupation]
  · have hs:unsqueeze (squeeze x)=x:=unsqueeze_squeeze x h0
    have hOut:0<min u (u+z)∨max u (u+z)<0:=by
      have hza:=le_abs_self z
      have hzb:=neg_abs_le z
      by_cases hu:0≤u
      · rw [abs_of_nonneg hu] at hfar;omega
      · rw [abs_of_nonpos (by omega:u≤0)] at hfar;omega
    have hne:x≠u∧x≠u+z:=by
      have h1:=abs_le.mp hx
      have hza:=le_abs_self z
      have hzb:=neg_abs_le z
      by_cases hu:0≤u
      · rw [abs_of_nonneg hu] at hfar;omega
      · rw [abs_of_nonpos (by omega:u≤0)] at hfar;omega
    have H:=orderArrowUpdate_far η u z {squeeze x} hOut (fun y hy=>by have he:=Finset.mem_singleton.mp hy;rw [he,hs];exact hne) (squeeze x) (Finset.mem_singleton_self _)
    unfold palmOccupation
    rw [if_neg h0,if_neg h0,H]
def orderEnvGenerator (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),(F (orderArrowUpdate η u z)-F η)
theorem orderEnvGenerator_cutoff (S:Finset ℤ) (p:ℤ→ℝ) (R L K:ℤ) (hR:0≤R) (hL:∀z∈S,|z|≤L) (hK:R+L≤K)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (η:ℤ→Bool):
    orderEnvGenerator S p R L F η=∑z∈S,p z*∑u∈Finset.Icc (-K) K,(F (orderArrowUpdate η u z)-F η):=by
  unfold orderEnvGenerator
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
    rw [orderArrowUpdate_farPhysical R F hF hR η u z (by linarith [hL z hz]),sub_self]
theorem orderEnvGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (F:(ℤ→Bool)→ℝ) (M:ℝ) (hM:∀η,|F η|≤M) (η:ℤ→Bool):
    |orderEnvGenerator S p R L F η|≤(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*M):=by
  unfold orderEnvGenerator
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑z∈S,p z*((2*((R+L:ℤ):ℝ)+1)*(2*M)):=by
      apply Finset.sum_le_sum;intro z hz
      rw [abs_mul,abs_of_nonneg (hp z)]
      apply mul_le_mul_of_nonneg_left _ (hp z)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑u∈Finset.Icc (-(R+L)) (R+L),2*M:=Finset.sum_le_sum fun u _=>(abs_sub _ _).trans (by linarith [hM (orderArrowUpdate η u z),hM η])
        _=_:=by
          rw [Finset.sum_const,nsmul_eq_mul,Int.card_Icc]
          have hh:0≤R+L+1- -(R+L):=by omega
          rw [show R+L+1- -(R+L)=2*(R+L)+1 by ring]
          have H:((2*(R+L)+1).toNat:ℤ)=2*(R+L)+1:=Int.toNat_of_nonneg (by omega)
          rw [←Int.cast_natCast, H]
          push_cast;ring
    _=_:=by rw [←Finset.sum_mul];ring
theorem orderEnvGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (orderEnvGenerator S p R L F):=by
  unfold orderEnvGenerator
  apply Finset.measurable_sum;intro z hz
  apply Measurable.const_mul
  apply Finset.measurable_sum;intro u hu
  exact (hF.comp (orderArrowUpdate_measurable u z)).sub hF
#print axioms orderPhysicalSupport_cylinder
#print axioms orderArrowUpdate_farPhysical
#print axioms orderEnvGenerator_cutoff
#print axioms orderEnvGenerator_bound
#print axioms orderEnvGenerator_measurable
end
end ASEP1D
