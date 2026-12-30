import ASEP1DAmbientWeightedCutoffPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def ambientRateBound (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (C:ℝ):ℝ:=
  (∑i:{z:Site//z∈embeddedSupport S},p i.val.1)*((Finset.Icc (-(R+L)) (R+L)).card:ℝ)*(2*C)
theorem ambientRateCutoff_intersect (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (hφ:φ 0=0) (R L:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (hF:orderPhysicalSupport R F) (η:ℤ→Bool) (i:{z:Site//z∈embeddedSupport S}) (A:Finset ℤ):
    (∑u∈A,p i.val.1*φ (F (orderArrowUpdate η u i.val.1)-F η))=
      ∑u∈A∩Finset.Icc (-(R+L)) (R+L),p i.val.1*φ (F (orderArrowUpdate η u i.val.1)-F η):=by
  symm
  apply Finset.sum_subset (Finset.inter_subset_left)
  intro u hu hn
  have hnot:u∉Finset.Icc (-(R+L)) (R+L):=fun H=>hn (Finset.mem_inter.mpr ⟨hu,H⟩)
  have hf:R+L< |u|:=by
    rw [Finset.mem_Icc] at hnot
    by_contra! h
    exact hnot (abs_le.mp h)
  rw [orderArrowUpdate_farPhysical R F hF hR η u i.val.1 (by linarith [hZ _ (embeddedDirection_mem S i)]),sub_self,hφ,mul_zero]
theorem ambientRateCutoff_boundAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F)
    (C:ℝ) (hC:∀η,|F η|≤C) (φ:ℝ→ℝ) (hφ:φ 0=0) (hφB:∀x:ℝ,|x|≤2*C→|φ x|≤2*C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀K:ℕ,|ambientRateCutoff S p F φ a t K|≤ambientRateBound S p R L C:=by
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  filter_upwards [ambientRateCutoff_reindexAE S hS ρ hρ hρ1 p hp F φ hφ] with a ha
  intro t K
  rw [ha t K]
  rw [Finset.sum_congr rfl (fun i hi=>ambientRateCutoff_intersect S p F φ hφ R L hR hZ hF _ i _)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i:{z:Site//z∈embeddedSupport S},p i.val.1*((Finset.Icc (-(R+L)) (R+L)).card:ℝ)*(2*C):=by
      apply Finset.sum_le_sum;intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      let A:=Finset.Icc (ambientTagOffset S a t-(K:ℤ)) (ambientTagOffset S a t+(K:ℤ))∩Finset.Icc (-(R+L)) (R+L)
      let η:=actualAmbientOrderEnv S a t
      calc
        _≤∑u∈A,p i.val.1*(2*C):=by
          apply Finset.sum_le_sum;intro u hu
          rw [abs_mul,abs_of_nonneg (hp i.val.1)]
          exact mul_le_mul_of_nonneg_left (hφB _ ((abs_sub _ _).trans (by linarith [hC (orderArrowUpdate η u i.val.1),hC η]))) (hp _)
        _≤∑u∈Finset.Icc (-(R+L)) (R+L),p i.val.1*(2*C):=Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _=>mul_nonneg (hp i.val.1) (mul_nonneg (by norm_num) hC0))
        _=_:=by simp [nsmul_eq_mul];ring
    _=_:=by unfold ambientRateBound;rw [Finset.sum_mul,Finset.sum_mul]
theorem ambientRateCutoff_eventuallyAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F)
    (φ:ℝ→ℝ) (hφ:φ 0=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀ᶠ K:ℕ in atTop,
      ambientRateCutoff S p F φ a t K=ambientTransformedGenerator S p F φ R L (actualAmbientOrderEnv S a t):=by
  filter_upwards [ambientRateCutoff_reindexAE S hS ρ hρ hρ1 p hp F φ hφ] with a ha
  intro t
  let X:=ambientTagOffset S a t
  filter_upwards [eventually_ge_atTop (Int.natAbs X+Int.natAbs (R+L))] with K hK
  have H:|X|+|R+L|≤(K:ℤ):=by rw [←Int.natCast_natAbs,←Int.natCast_natAbs];exact_mod_cast hK
  rw [ha t K]
  rw [Finset.sum_congr rfl (fun i hi=>ambientRateCutoff_intersect S p F φ hφ R L hR hZ hF _ i _)]
  unfold ambientTransformedGenerator
  have hE:Finset.Icc (X-(K:ℤ)) (X+(K:ℤ))∩Finset.Icc (-(R+L)) (R+L)=Finset.Icc (-(R+L)) (R+L):=by
    apply Finset.inter_eq_right.mpr
    intro x hx;rw [Finset.mem_Icc] at hx ⊢
    have h1:=le_abs_self X
    have h2:=neg_abs_le X
    have h3:=le_abs_self (R+L)
    omega
  rw [hE]
#print axioms ambientRateCutoff_intersect
#print axioms ambientRateCutoff_boundAE
#print axioms ambientRateCutoff_eventuallyAE
end
end ASEP1D
