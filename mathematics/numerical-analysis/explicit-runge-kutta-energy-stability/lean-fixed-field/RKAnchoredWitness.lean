import RKGroundReduction
import RKAnchoredGramCone
import RKStrictGram
open scoped Matrix BigOperators InnerProductSpace
namespace RKCertificateDual
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
def canonicalGroundUnit (I : Type*) [Fintype I] : EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun i => i.elim 1 (fun _ => 0))

theorem gram_with_canonical_unit_of_psd (G : Matrix I I ℝ) (hG : G.PosSemidef) :
    ∃ (p : I → EuclideanSpace ℝ (Option I)),
      ‖canonicalGroundUnit I‖=1 ∧ (∀ i, ⟪canonicalGroundUnit I,p i⟫_ℝ=0) ∧ gram p=G := by
  classical
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  let u := canonicalGroundUnit I
  let p (j : I) : EuclideanSpace ℝ (Option I) := WithLp.toLp 2 (fun i => i.elim 0 (fun i => B i j))
  have huo : ⟪u,u⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,canonicalGroundUnit,dotProduct,Fintype.sum_option]
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq] at huo
    nlinarith [norm_nonneg u]
  · intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,p,canonicalGroundUnit,dotProduct,Fintype.sum_option]
  · ext i j
    have hh : gram p i j = ⟪p i,p j⟫_ℝ := rfl
    rw [hh,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
    simp [p,dotProduct,Fintype.sum_option,mul_comm]

end
end RKCertificateDual
open Filter Set Metric
open scoped BigOperators InnerProductSpace NNReal Topology
namespace RKUniform
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem every_small_amplitude_has_actual_instability_samples
    (A : Tableau n) (t h Λ : ℝ) (hh : 0 < h) (hΛ : 0 < Λ)
    (u : H) (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1)
    (horth : ∀ i, ⟪u,p i⟫_ℝ=0) (hr : ∀ i, r i≤0)
    (hstrict : ∀ i j, i≠j → A.c i=A.c j →
      ‖p i-p j‖ < Λ*‖h • (rayStageVec A p i-rayStageVec A p j)‖)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∃ (L : ℝ≥0) (R B : ℝ), (L:ℝ) < Λ ∧ 0 < R ∧ 0 < B ∧
      ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧
        (∀ i, ‖witnessSlope A h u p r δ i‖ ≤ δ*B) ∧
        (∀ i, dist (witnessState A h u p r δ i) u < 1/4) ∧
        (∀ i, ⟪witnessState A h u p r δ i,witnessSlope A h u p r δ i⟫_ℝ = δ^2*r i) ∧
        (∀ i j, i ≠ j → t+A.c i*h=t+A.c j*h →
          δ*R ≤ dist (witnessState A h u p r δ i) (witnessState A h u p r δ j)) ∧
        (∀ i j, t+A.c i*h=t+A.c j*h →
          dist (witnessSlope A h u p r δ i) (witnessSlope A h u p r δ j) ≤
          (L:ℝ)*dist (witnessState A h u p r δ i) (witnessState A h u p r δ j)) ∧
        ‖u‖ < ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖ := by
  classical
  let X (δ : ℝ) := witnessState A h u p r δ
  let K (δ : ℝ) := witnessSlope A h u p r δ
  let V (δ : ℝ) := normalizedSlope A h u p r δ
  let Z (δ : ℝ) (i j : Fin n) := h • (rayStageVec A (V δ) i-rayStageVec A (V δ) j)
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  let F := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ A.c e.1 = A.c e.2}
  have hV (i) : ContinuousAt (fun δ => V δ i) 0 := normalizedSlope_cont A h u p r i
  have hK (i) : ContinuousAt (fun δ => K δ i) 0 := by
    simp_rw [K,witnessSlope_normalize]
    exact continuousAt_id.smul (hV i)
  have hX (i) : ContinuousAt (fun δ => X δ i) 0 := by
    unfold X witnessState
    exact continuousAt_const.add ((ca_finite_sum _ 0 (fun j =>
      continuousAt_const.smul (hK j))).const_smul h)
  have hX0 (i) : X 0 i=u := by simp [X,witnessState,witnessSlope]
  have hD (i) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    exact ca_finite_sum _ 0 (fun j => continuousAt_const.mul (radialAmplitude_cont A h _ j))
  have hZ (i j) : ContinuousAt (fun δ => Z δ i j) 0 := by
    unfold Z rayStageVec
    exact ((ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k))).sub
      (ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k)))).const_smul h
  have hv0 : V 0=p := funext (normalizedSlope_zero A h u p r)
  have hL_each (e : F) : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    have hc : Continuous (fun L' : ℝ => L' * ‖Z 0 e.val.1 e.val.2‖) := by fun_prop
    have hh' : ‖p e.val.1-p e.val.2‖ < Λ * ‖Z 0 e.val.1 e.val.2‖ := by
      simpa [Z,hv0] using hstrict e.val.1 e.val.2 e.property.1 e.property.2
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (Ioi_mem_nhds hh'))
  have hL_pack : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      0 < L' ∧ L'<Λ ∧ ∀ e : F, ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,
      Filter.eventually_all.mpr hL_each] with L' h0 h1 hp
    exact ⟨h0,h1,hp⟩
  obtain ⟨L',hL0,hL1,hLt⟩ := hL_pack.exists
  let L : ℝ≥0 := ⟨L',le_of_lt hL0⟩
  have hZpos (e : F) : 0 < ‖Z 0 e.val.1 e.val.2‖ := by
    by_contra! hn
    exact (not_lt_of_ge (norm_nonneg _)) ((hLt e).trans_le (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL0) hn))
  have hRe_each (e : F) : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      R' < ‖Z 0 e.val.1 e.val.2‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hZpos e))
  have hR_pack : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < R' ∧ ∀ e : F, R' < ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [self_mem_nhdsWithin,Filter.eventually_all.mpr hRe_each] with R' hp h
    exact ⟨hp,h⟩
  obtain ⟨R',hR0,hRz⟩ := hR_pack.exists
  have hZev (e : F) : ∀ᶠ δ : ℝ in nhds 0,
      R' < ‖Z δ e.val.1 e.val.2‖ ∧
      ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖ := by
    have hz := (hZ e.val.1 e.val.2).norm
    have hl := ((hV e.val.1).sub (hV e.val.2)).norm
    exact (hz.eventually (Ioi_mem_nhds (hRz e))).and
      (hl.eventually_lt ((continuousAt_const (y := (L:ℝ))).mul hz) (by simpa [hv0,L] using hLt e))
  let B₀ := 1+∑ i, ‖p i‖
  have hB0 : 0 < B₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hVev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, ‖V δ i‖ < B₀ := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (p j)) (Finset.mem_univ i)
    have h0 : ‖V 0 i‖ < B₀ := by rw [hv0]; dsimp [B₀]; linarith
    exact (hV i).norm.eventually (Iio_mem_nhds h0)
  have hXev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, dist (X δ i) u < 1/4 :=
    ((hX i).dist continuousAt_const).eventually (Iio_mem_nhds (by change dist (X 0 i) u < _; rw [hX0,dist_self]; norm_num))
  have hDev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, D δ i ≠ 0 :=
    (hD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  have hGev := normalizedGrowth_positive A h u p r hu horth hbad
  refine ⟨L,R',B₀,hL1,hR0,hB0,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hZev),
    mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hVev),
    mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hXev),
    mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hDev),hGev] with δ hδ hz hv hx hd hG
  have hre (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ = δ^2*r i :=
    witnessDissipation_exact A h u p r hu horth δ i (hd i)
  have hseptime (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) : A.c i=A.c j :=
    mul_right_cancel₀ (ne_of_gt hh) (add_left_cancel he)
  have hsep (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) (hne : i≠j) :
      δ*R' ≤ dist (X δ i) (X δ j) := by
    have hs := (hz ⟨(i,j),hne,hseptime i j he⟩).1
    rw [dist_eq_norm,witnessState_normalize_diff,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hs) (le_of_lt hδ)
  have hcmp (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) :
      dist (K δ i) (K δ j) ≤ (L:ℝ)*dist (X δ i) (X δ j) := by
    by_cases hn : i=j
    · rw [hn,dist_self,dist_self,mul_zero]
    · have hs := (hz ⟨(i,j),hn,hseptime i j he⟩).2
      have hk (i : Fin n) : K δ i=δ • V δ i := witnessSlope_normalize A h u p r δ i
      have hXd : X δ i-X δ j=δ • Z δ i j := witnessState_normalize_diff A h u p r δ i j
      rw [dist_eq_norm,dist_eq_norm,hk i,hk j,← smul_sub,hXd,norm_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos hδ]
      calc
        _ ≤ δ*((L:ℝ)*‖Z δ i j‖) := mul_le_mul_of_nonneg_left hs.le hδ.le
        _ = _ := by ring
  have hqb (i : Fin n) : ‖K δ i‖ ≤ δ*B₀ := by
    change ‖witnessSlope A h u p r δ i‖ ≤ _
    rw [witnessSlope_normalize,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hv i).le hδ.le
  exact ⟨hδ,hqb,hx,hre,fun i j hne he => hsep i j he hne,hcmp,hG⟩

theorem prepended_ground_exact_samples
    (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ) (δ : ℝ) :
    witnessSlope (prependGround A) h u (Fin.cases 0 p) (Fin.cases 0 r) δ 0 = 0 ∧
    witnessState (prependGround A) h u (Fin.cases 0 p) (Fin.cases 0 r) δ 0 = u := by
  constructor
  · rw [witnessSlope,radialAmplitude]
    simp [dissNumerator,rayStageVec,prependGround]
  · simp [witnessState,prependGround]

end
end RKUniform


namespace RKUniform
open RKCertificateDual
open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology
noncomputable section
variable {n : ℕ}

theorem anchored_order_forces_concrete_witness_directions
    (A : Tableau n) (hred : ReducedKeys A) (hground : ∀ i, A.c i = 0 → A.a i ≠ 0)
    (horder : orderFiveZeroStartPlane A) (h Λ : ℝ) (hh : 0 < h) (hΛ : 0 < Λ) :
    ∃ (p : Fin (n+1) → EuclideanSpace ℝ (Option (Fin n))) (r : Fin (n+1) → ℝ),
      p 0=0 ∧ r 0=0 ∧ ‖canonicalGroundUnit (Fin n)‖=1 ∧
      (∀ i, ⟪canonicalGroundUnit (Fin n),p i⟫_ℝ=0) ∧ (∀ i, r i≤0) ∧
      (∀ i j, i ≠ j → (prependGround A).c i=(prependGround A).c j →
        ‖p i-p j‖ < Λ*‖h • (rayStageVec (prependGround A) p i-rayStageVec (prependGround A) p j)‖) ∧
      0 < 2*h*(∑ i,(prependGround A).b i*r i) -
        h^2*pairing (fun i j => m (prependGround A).a (prependGround A).b i j) p := by
  let ρ := Λ*h
  obtain ⟨G,hG,hStrict,r,hr,hBad⟩ := exists_strict_anchored_instability_data A hred hground horder
    ρ (mul_pos hΛ hh)
  obtain ⟨p,hu,huo,hGram⟩ := gram_with_canonical_unit_of_psd G hG
  let v : Fin (n+1) → EuclideanSpace ℝ (Option (Fin n)) := Fin.cases 0 p
  let z : Fin (n+1) → ℝ := Fin.cases 0 (fun i => h*r i)
  let A' := prependGround A
  have hneg (i : Fin (n+1)) : z i ≤ 0 := by
    induction i using Fin.cases with
    | zero => simp [z]
    | succ i => exact mul_nonpos_of_nonneg_of_nonpos hh.le (hr i)
  have horth (i : Fin (n+1)) : ⟪canonicalGroundUnit (Fin n),v i⟫_ℝ=0 := by
    induction i using Fin.cases with
    | zero => simp [v]
    | succ i => exact huo i
  have he (e : Edges A') :
      ‖v e.val.1-v e.val.2‖ < Λ*‖h • (rayStageVec A' v e.val.1-rayStageVec A' v e.val.2)‖ := by
    have hd : 0 < frobenius (anchoredQ A ρ e) (gram p) := by simpa only [hGram] using hStrict e
    rw [anchoredQ_frob_gram,q_pairing] at hd
    have hRow :
        (∑ j, rowDiff A' e j • v j) =
          rayStageVec A' v e.val.1-rayStageVec A' v e.val.2 := by
      simp [rowDiff,rayStageVec,sub_smul,Finset.sum_sub_distrib]
    change 0 < ρ^2*‖∑ j,rowDiff A' e j • v j‖^2-‖v e.val.1-v e.val.2‖^2 at hd
    rw [hRow,← mul_pow] at hd
    have ht := (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ρ*‖rayStageVec A' v e.val.1-rayStageVec A' v e.val.2‖)).mp (sub_pos.mp hd)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,← mul_assoc]
    exact ht
  have hpw :
      pairing (fun i j => m A'.a A'.b i j) v = frobenius (uniformM A) G := by
    rw [← hGram,frobenius_gram_pairing]
    unfold pairing
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cases_zero,inner_zero_left,mul_zero,Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp [A',prependGround,m,uniformM]
  have hmass : (∑ i, A'.b i*z i)=h*∑ i,A.b i*r i := by
    rw [Fin.sum_univ_succ]
    simp only [A',prependGround,Fin.cases_zero,Fin.cases_succ,z,zero_mul,zero_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨v,z,rfl,rfl,hu,horth,hneg,?_,?_⟩
  · intro i j hij htime
    rcases lt_or_gt_of_ne hij with l|l
    · exact he ⟨(i,j),l,htime⟩
    · have hh' := he ⟨(j,i),l,htime.symm⟩
      change ‖v j-v i‖ < Λ*‖h • (rayStageVec A' v j-rayStageVec A' v i)‖ at hh'
      rw [norm_sub_rev (v j) (v i),norm_smul,norm_sub_rev (rayStageVec A' v j) (rayStageVec A' v i)] at hh'
      rw [norm_smul]
      exact hh'
  · rw [hmass,hpw]
    convert mul_pos (sq_pos_of_pos hh) hBad using 1 <;> ring

end
end RKUniform
