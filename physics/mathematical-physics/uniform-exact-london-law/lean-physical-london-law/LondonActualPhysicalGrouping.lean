import LondonActualGridOffsets
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

abbrev LondonSpace := EuclideanSpace ℝ (Fin 3)

lemma actual_london_real_bin_placement {m:ℤ}(hm:0<m)(q:ℤ)(x:ℝ):
    ((m*londonBin m q ⌊x⌋-q:ℤ):ℝ)≤x ∧ x<((m*londonBin m q ⌊x⌋-q:ℤ):ℝ)+(m:ℝ):=by
  have hE:=Int.mul_ediv_add_emod (⌊x⌋+q) m
  have hr0:=Int.emod_nonneg (⌊x⌋+q) hm.ne'
  have hr1:=Int.emod_lt_of_pos (⌊x⌋+q) hm
  have hL:m*londonBin m q ⌊x⌋-q≤⌊x⌋:=by unfold londonBin; omega
  have hU:⌊x⌋+1≤m*londonBin m q ⌊x⌋-q+m:=by unfold londonBin; omega
  have hl:((m*londonBin m q ⌊x⌋-q:ℤ):ℝ)≤(⌊x⌋:ℝ):=by exact_mod_cast hL
  have hu:(⌊x⌋:ℝ)+1≤((m*londonBin m q ⌊x⌋-q:ℤ):ℝ)+(m:ℝ):=by exact_mod_cast hU
  exact ⟨hl.trans (Int.floor_le x),(Int.lt_floor_add_one x).trans_le hu⟩

lemma actual_london_coordinate_dist (x y:LondonSpace)(k:Fin 3): |x k-y k|≤dist x y:=by
  rw [EuclideanSpace.dist_eq]
  have H:(dist (x k) (y k))^2≤∑l,(dist (x l) (y l))^2:=
    Finset.single_le_sum (f:=fun l=>(dist (x l) (y l))^2) (fun l _=>sq_nonneg _) (Finset.mem_univ k)
  rw [Real.dist_eq] at H
  have Hnonneg:0≤∑l,(dist (x l) (y l))^2:=Finset.sum_nonneg (fun l _=>sq_nonneg _)
  exact (Real.le_sqrt (abs_nonneg _) Hnonneg).2 H

lemma actual_london_dist_of_coordinate_bound (x y:LondonSpace){L:ℝ}(hL:0≤L)
    (h:∀k:Fin 3,|x k-y k|≤L): dist x y≤3*L:=by
  rw [EuclideanSpace.dist_eq]
  have H:(∑k,(dist (x k) (y k))^2)≤3*L^2:=by
    calc
      _≤∑k:Fin 3,L^2:=Finset.sum_le_sum (fun k _=>by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h k) _)
      _=_:=by norm_num
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [H,sq_nonneg L]

variable {S:Type*} [Fintype S] [DecidableEq S]

/-- Actual three-dimensional grouping at arbitrary finitely many nuclear
positions. Explicit cost bound for the finite logarithmic and cubical
shift construction. The output labels define a genuine partition and
every cell has its own uniform cardinality bound. -/
theorem actual_london_explicit_bounded_grouping (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
    (y:S→LondonSpace){R:ℝ}(hR:0<R)(hOther:∀i:S,∃j:S,j≠i)
    (hsep:∀i j:S,i≠j→R≤dist (y i) (y j))
    {Q:ℝ}(hQ:1≤Q){m M:ℤ}(hm:0<m)(hM:0<M):
    ∃g:S→ℤ×(Fin 3→ℤ),
      (∀i:S,((Finset.univ.filter (fun j=>g j=g i)).card:ℝ)≤(6*(M:ℝ)+1)^3) ∧
      (1/2:ℝ)*(∑i,∑j,if g i≠g j then (dist (y i) (y j)^6)⁻¹ else 0)
      ≤ (8192*Q^(-3:ℝ)+(Real.log Q+1)/(m:ℝ)+3*(Q*Real.exp (m:ℝ)+1)/(M:ℝ))*
          londonWeight (fun i j=>dist (y i) (y j)):=by
  classical
  have hDim:Module.finrank ℝ LondonSpace=3:=by simp [LondonSpace,finrank_euclideanSpace]
  let s:=londonNearestDist y
  have hNd:=actual_london_nearest_distance y hOther hR hsep
  have hs:∀i,0<s i:=fun i=>hR.trans_le (hNd i).1
  let w:=fun i j:S=>(dist (y i) (y j)^6)⁻¹
  let W:=londonWeight (fun i j=>dist (y i) (y j))
  have hw:∀i j,0≤w i j:=by intro i j; unfold w; positivity
  have hW:0≤W:=actual_london_weight_nonnegative _
  have hDiag:∀i,w i i=0:=by intro i; simp [w]
  have hSum:(∑i,∑j,w i j)=2*W:=by
    unfold W londonWeight orderedPairWeight
    change _=2*(1/2*(∑i,∑j∈Finset.univ.erase i,w i j))
    have he:∀i,(∑j,w i j)=(∑j∈Finset.univ.erase i,w i j):=by
      intro i
      rw [←Finset.sum_erase_add Finset.univ (w i) (Finset.mem_univ i),hDiag,add_zero]
    simp_rw [he]
    ring
  let w0:=fun i j:S=>if dist (y i) (y j)≤Q*min (s i) (s j) then w i j else 0
  have hw0:∀i j,0≤w0 i j:=by intro i j; unfold w0; split_ifs <;> [exact hw i j; norm_num]
  have hw0le:∀i j,w0 i j≤w i j:=by intro i j; unfold w0; split_ifs <;> [rfl;exact hw i j]
  have hnear:∀i j,0<w0 i j→i≠j ∧ dist (y i) (y j)≤Q*min (s i) (s j):=by
    intro i j H
    have h:dist (y i) (y j)≤Q*min (s i) (s j):=by
      by_contra hh; simp [w0,hh] at H
    have hn:i≠j:=by
      intro he; subst j; have H0:=hDiag i; simp [w0,H0] at H
    exact ⟨hn,h⟩
  have hFar:(1/2:ℝ)*(∑i,∑j,(w i j-w0 i j))≤8192*Q^(-3:ℝ)*W:=by
    have H:=actual_london_discarded_distant_pairs μ hDim y hR hOther hsep hQ
    unfold londonDistantPairWeight at H
    change _≤8192*Q^(-3:ℝ)*W at H
    convert H using 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change w i j-w0 i j=(if Q*min (s i) (s j)<dist (y i) (y j) then w i j else 0)
    unfold w0
    by_cases h: Q*min (s i) (s j)<dist (y i) (y j)
    · rw [if_neg (not_le.mpr h),if_pos h,sub_zero]
    · rw [if_pos (le_of_not_gt h),if_neg h]; ring
  have hQp:0<Q:=zero_lt_one.trans_le hQ
  let a:=fun i:S=>⌊Real.log (s i)⌋
  have hLog:∀i j,0<w0 i j→((a j-a i).natAbs:ℝ)≤Real.log Q+1:=by
    intro i j H
    obtain ⟨hne,Hn⟩:=hnear i j H
    have hij:s i≤dist (y i) (y j):=(hNd i).2.1 j hne.symm
    have hji:s j≤dist (y i) (y j):=by simpa [dist_comm (y i) (y j)] using (hNd j).2.1 i hne
    have H1:s j≤Q*s i:=hji.trans (Hn.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hQp.le))
    have H2:s i≤Q*s j:=hij.trans (Hn.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hQp.le))
    have L1:=Real.log_le_log (hs j) H1
    have L2:=Real.log_le_log (hs i) H2
    rw [Real.log_mul hQp.ne' (hs i).ne'] at L1
    rw [Real.log_mul hQp.ne' (hs j).ne'] at L2
    have hA:|Real.log (s j)-Real.log (s i)|≤Real.log Q:=abs_le.mpr ⟨by linarith,by linarith⟩
    exact (actual_london_floor_diff (Real.log (s i)) (Real.log (s j))).trans (by linarith)
  obtain ⟨q,hq,hLoss0⟩:=actual_london_common_weighted_offset a w0 hw0 hLog hm
  let b:=fun i=>londonBin m q (a i)
  let u:=fun i=>Real.exp ((m*b i-q:ℤ):ℝ)
  have hu:∀i,0<u i:=fun i=>Real.exp_pos _
  have hBounds:∀i,u i≤s i ∧ s i≤Real.exp (m:ℝ)*u i:=by
    intro i
    have H:=actual_london_real_bin_placement hm q (Real.log (s i))
    change ((m*b i-q:ℤ):ℝ)≤Real.log (s i) ∧ Real.log (s i)<((m*b i-q:ℤ):ℝ)+(m:ℝ) at H
    constructor
    · change Real.exp _≤s i
      rw [←Real.exp_log (hs i)]
      exact Real.exp_le_exp.mpr H.1
    · change s i≤Real.exp (m:ℝ)*Real.exp _
      rw [←Real.exp_add,add_comm,←Real.exp_log (hs i)]
      exact Real.exp_le_exp.mpr H.2.le
  let w1:=fun i j:S=>if b i=b j then w0 i j else 0
  have hw1:∀i j,0≤w1 i j:=by intro i j; unfold w1; split_ifs <;> [exact hw0 i j; norm_num]
  have hw1le:∀i j,w1 i j≤w0 i j:=by intro i j; unfold w1; split_ifs <;> [rfl;exact hw0 i j]
  have hSum0:(∑i,∑j,w0 i j)≤2*W:=by rw [←hSum]; exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hw0le i j))
  have hSum1:(∑i,∑j,w1 i j)≤2*W:=by
    apply le_trans (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hw1le i j))) hSum0
  have hmReal:0<(m:ℝ):=by exact_mod_cast hm
  have hMReal:0<(M:ℝ):=by exact_mod_cast hM
  have hLogpos:0≤(Real.log Q+1)/(m:ℝ):=by have :=Real.log_nonneg hQ; positivity
  have hSpacepos:0≤(Q*Real.exp (m:ℝ)+1)/(M:ℝ):=by positivity
  have hLoss0':(∑i,∑j,(w0 i j-w1 i j))≤(Real.log Q+1)/(m:ℝ)*(2*W):=by
    have he:∀i j,w0 i j-w1 i j=if b i≠b j then w0 i j else 0:=by
      intro i j
      unfold w1
      by_cases h:b i=b j <;> simp [h]
    simp_rw [he]
    exact hLoss0.trans (mul_le_mul_of_nonneg_left hSum0 hLogpos)
  let c:=fun k:Fin 3=>fun i:S=>⌊y i k/u i⌋
  have hc:∀k i j,0<w1 i j→((c k j-c k i).natAbs:ℝ)≤Q*Real.exp (m:ℝ)+1:=by
    intro k i j H
    have hb:b i=b j:=by by_contra h; simp [w1,h] at H
    have H0:0<w0 i j:=by simpa [w1,hb] using H
    obtain ⟨_,Hn⟩:=hnear i j H0
    have heq:u j=u i:=by simp [u,hb]
    have Hdist:dist (y i) (y j)≤Q*Real.exp (m:ℝ)*u i:=by
      calc
        _≤Q*min (s i) (s j):=Hn
        _≤Q*s i:=mul_le_mul_of_nonneg_left (min_le_left _ _) hQp.le
        _≤_:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hBounds i).2 hQp.le
    have Hcoord:=actual_london_coordinate_dist (y j) (y i) k
    rw [dist_comm (y j) (y i)] at Hcoord
    have HH:|y j k/u j-y i k/u i|≤Q*Real.exp (m:ℝ):=by
      rw [heq,←sub_div,abs_div,abs_of_pos (hu i),div_le_iff₀ (hu i)]
      exact Hcoord.trans Hdist
    exact (actual_london_floor_diff (y i k/u i) (y j k/u j)).trans (by linarith)
  have hOffsets:∀k:Fin 3,∃qk:ℤ,qk∈Finset.Ico 0 M ∧
      (∑i,∑j,if londonBin M qk (c k i)≠londonBin M qk (c k j) then w1 i j else 0)
      ≤(Q*Real.exp (m:ℝ)+1)/(M:ℝ)*(∑i,∑j,w1 i j):=
    fun k=>actual_london_common_weighted_offset (c k) w1 hw1 (hc k) hM
  choose t ht hTloss using hOffsets
  let g:=fun i:S=>(b i,fun k:Fin 3=>londonBin M (t k) (c k i))
  refine ⟨g,?_,?_⟩
  · intro i
    let I:=Finset.univ.filter (fun j=>g j=g i)
    have hSame:∀j∈I,b j=b i:=fun j hj=>congrArg Prod.fst (Finset.mem_filter.mp hj).2
    have hUsame:∀j∈I,u j=u i:=by intro j hj; simp [u,hSame j hj]
    have hGroupSep:∀j∈I,∀l∈I,j≠l→u i≤dist (y j) (y l):=by
      intro j hj l hl hne
      rw [←hUsame j hj]
      exact (hBounds j).1.trans ((hNd j).2.1 l hne.symm)
    have hClose:∀j∈I,dist (y j) (y i)≤3*(M:ℝ)*u i:=by
      intro j hj
      rw [mul_assoc]
      apply actual_london_dist_of_coordinate_bound _ _ (by positivity)
      intro k
      have hbin:londonBin M (t k) (c k j)=londonBin M (t k) (c k i):=
        congrFun (congrArg Prod.snd (Finset.mem_filter.mp hj).2) k
      have Hj:=actual_london_real_bin_placement hM (t k) (y j k/u j)
      have Hi:=actual_london_real_bin_placement hM (t k) (y i k/u i)
      change ((M*londonBin M (t k) (c k j)-t k:ℤ):ℝ)≤y j k/u j ∧
        y j k/u j<((M*londonBin M (t k) (c k j)-t k:ℤ):ℝ)+(M:ℝ) at Hj
      change ((M*londonBin M (t k) (c k i)-t k:ℤ):ℝ)≤y i k/u i ∧
        y i k/u i<((M*londonBin M (t k) (c k i)-t k:ℤ):ℝ)+(M:ℝ) at Hi
      rw [hbin,hUsame j hj] at Hj
      have HH: |y j k/u i-y i k/u i|≤(M:ℝ):=abs_le.mpr ⟨by linarith [Hi.1,Hi.2,Hj.1,Hj.2],by linarith [Hi.1,Hi.2,Hj.1,Hj.2]⟩
      rwa [←sub_div,abs_div,abs_of_pos (hu i),div_le_iff₀ (hu i)] at HH
    have H:=actual_london_cardinality_ball μ hDim y (y i) (s:=u i) (L:=3*(M:ℝ)) (hu i) (by positivity) hGroupSep hClose
    convert H using 2 <;> ring
  · let v:=fun k:Fin 3=>fun i j:S=>if londonBin M (t k) (c k i)≠londonBin M (t k) (c k j) then w1 i j else 0
    let loss:=fun i j:S=>if g i≠g j then w i j else 0
    have hv:∀k i j,0≤v k i j:=by intro k i j; unfold v; split_ifs <;> [exact hw1 i j; norm_num]
    have hpoint:∀i j,loss i j≤(w i j-w0 i j)+(w0 i j-w1 i j)+(∑k,v k i j):=by
      intro i j
      have hnv:0≤∑k,v k i j:=Finset.sum_nonneg (fun k _=>hv k i j)
      by_cases h:g i=g j
      · rw [show loss i j=0 by simp [loss,h]]
        linarith only [hw0le i j,hw1le i j,hnv]
      · rw [show loss i j=w i j by simp [loss,h]]
        by_cases hb:b i=b j
        · have H:∃k:Fin 3,londonBin M (t k) (c k i)≠londonBin M (t k) (c k j):=by
            by_contra H
            push_neg at H
            exact h (Prod.ext hb (funext H))
          obtain ⟨k,hk⟩:=H
          have Hs:v k i j≤∑l,v l i j:=Finset.single_le_sum (fun l _=>hv l i j) (Finset.mem_univ k)
          rw [show v k i j=w1 i j by simp [v,hk]] at Hs
          linarith
        · have H:w1 i j=0:=by simp [w1,hb]
          linarith only [H,hnv]
    have hTotal:(∑i,∑j,loss i j)≤(∑i,∑j,(w i j-w0 i j))+(∑i,∑j,(w0 i j-w1 i j))+(∑k,∑i,∑j,v k i j):=by
      have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint i j))
      simp only [Finset.sum_add_distrib] at H
      have he:(∑i:S,∑j:S,∑k:Fin 3,v k i j)=(∑k:Fin 3,∑i:S,∑j:S,v k i j):=by
        calc
          _=∑i:S,∑k:Fin 3,∑j:S,v k i j:=Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
          _=_:=Finset.sum_comm
      rw [he] at H
      exact H
    have hV:(∑k,∑i,∑j,v k i j)≤3*((Q*Real.exp (m:ℝ)+1)/(M:ℝ)*(2*W)):=by
      calc
        _≤∑k:Fin 3,(Q*Real.exp (m:ℝ)+1)/(M:ℝ)*(2*W):=
          Finset.sum_le_sum (fun k _=>(hTloss k).trans (mul_le_mul_of_nonneg_left hSum1 hSpacepos))
        _=_:=by norm_num
    change (1/2:ℝ)*(∑i,∑j,loss i j)≤_
    change _≤(8192*Q^(-3:ℝ)+(Real.log Q+1)/(m:ℝ)+3*(Q*Real.exp (m:ℝ)+1)/(M:ℝ))*W
    ring_nf at hFar hLoss0' hV ⊢
    linarith only [hTotal,hFar,hLoss0',hV]

#print axioms actual_london_explicit_bounded_grouping
end
end LondonLower
