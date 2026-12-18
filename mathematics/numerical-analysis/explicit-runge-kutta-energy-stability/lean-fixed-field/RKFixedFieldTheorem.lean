import RKAnchoredWitness
import RKGroundOrder
import RKExactSliceFamily
import RKExactSupportedLevel
import RKAnnularRecurrence
import RKGeometricTimeSeparation

namespace RKUniform
open RKExactExtension RKCertificateDual
open Filter Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff Topology NNReal
noncomputable section
variable {n : ℕ}

theorem construct_one_supported_anchored_RK_level
    (A : Tableau n) (hred : ReducedKeys A) (hground : ∀ i, A.c i = 0 → A.a i ≠ 0)
    (horder : orderFiveZeroStartPlane A) (h rt cap capT : ℝ)
    (hh : 0 < h) (hrt : 0 < rt) (hcap : 0 < cap)
    (α : ℝ≥0) (hα : 0 < (α:ℝ))
    (hTimes : ∀ i j : Fin (n+1), (prependGround A).c i ≠ (prependGround A).c j →
      rt ≤ dist ((prependGround A).c i*h) ((prependGround A).c j*h))
    (htimeBound : ∀ i : Fin (n+1), |(prependGround A).c i*h|+rt ≤ capT) :
    let H := EuclideanSpace ℝ (Option (Fin n))
    let u := canonicalGroundUnit (Fin n)
    let C : Set (ℝ × H) := Icc (-capT) capT ×ˢ closedBall u (1/2)
    ∃ W : SpatiallySeparatedRKLevel (prependGround A) u h rt α C, W.b < cap := by
  classical
  let H := EuclideanSpace ℝ (Option (Fin n))
  borelize H
  let u : H := canonicalGroundUnit (Fin n)
  let C : Set (ℝ × H) := Icc (-capT) capT ×ˢ closedBall u (1/2)
  let S := prependGround A
  let ψ : ContDiffBump (0:H) := ⟨1/2,1,by norm_num,by norm_num⟩
  let φ : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨K,hψ⟩ := compact_contDiff_lipschitz (ψ : H → ℝ) ψ.contDiff ψ.hasCompactSupport
  obtain ⟨KT,hφ⟩ := compact_contDiff_lipschitz (φ : ℝ → ℝ) φ.contDiff φ.hasCompactSupport
  obtain ⟨Λ,hΛ,hLev⟩ := choose_level_spatial_budget α
    (Fintype.card (Fin (n+1))) K KT rt hα (by positivity) K.2 KT.2 hrt
  obtain ⟨p,r,hp₀,hr₀,hu,huo,hr,hstrict,hBad⟩ :=
    anchored_order_forces_concrete_witness_directions A hred hground horder h Λ hh hΛ
  obtain ⟨CT,hC⟩ := compact_contDiff_lipschitz (sampleProjection u)
    (sampleProjection_structure u hu).1 (sampleProjection_structure u hu).2.1
  obtain ⟨L,R₀,B₀,hL,hR₀,hB₀,hev⟩ :=
    every_small_amplitude_has_actual_instability_samples S 0 h Λ hh hΛ u p r hu huo hr hstrict hBad
  let X (δ : ℝ) := witnessState S h u p r δ
  let P (δ : ℝ) := witnessSlope S h u p r δ
  let b := min (cap/2) (1/2)
  have hb : 0 < b := lt_min (half_pos hcap) (by norm_num)
  have hb₂ : b ≤ 1/2 := min_le_right _ _
  have hbcap : b < cap := (min_le_left _ _).trans_lt (half_lt_self hcap)
  let Q := ∑ i,-4*r i
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => by linarith [hr i])
  have hQev :=
    cutoff_slice_budget_for_small_positive_amplitude L Λ B₀ R₀ Q K CT
      (Fintype.card (Fin (n+1))) hL hR₀
  have hBsmall : ∀ᶠ δ : ℝ in 𝓝 0, δ*B₀ < Λ :=
    (show Continuous (fun δ : ℝ => δ*B₀) by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by simpa using hΛ))
  have hRsmall : ∀ᶠ δ : ℝ in 𝓝 0, δ*R₀ < 1/4 :=
    (show Continuous (fun δ : ℝ => δ*R₀) by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by norm_num))
  have hXsmall (i : Fin (n+1)) : ∀ᶠ δ : ℝ in 𝓝 0, ‖X δ i-u‖ < b/2 := by
    have hc (j : Fin (n+1)) : ContinuousAt (fun δ : ℝ => P δ j) 0 := by
      simp_rw [P,witnessSlope_normalize]
      exact continuousAt_id.smul (normalizedSlope_cont S h u p r j)
    have hcx : ContinuousAt (fun δ : ℝ => X δ i-u) 0 := by
      unfold X witnessState
      exact (continuousAt_const.add ((ca_finite_sum _ 0 (fun j =>
        continuousAt_const.smul (hc j))).const_smul h)).sub continuousAt_const
    exact hcx.norm.eventually (Iio_mem_nhds
      (by simp [X,witnessState,witnessSlope,half_pos hb]))
  have hall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
    (0 < δ ∧
        (∀ i, ‖P δ i‖ ≤ δ*B₀) ∧
        (∀ i, dist (X δ i) u < 1/4) ∧
        (∀ i, ⟪X δ i,P δ i⟫_ℝ = δ^2*r i) ∧
        (∀ i j, i ≠ j → 0+S.c i*h=0+S.c j*h → δ*R₀ ≤ dist (X δ i) (X δ j)) ∧
        (∀ i j, 0+S.c i*h=0+S.c j*h →
          dist (P δ i) (P δ j) ≤ (L:ℝ)*dist (X δ i) (X δ j)) ∧
        ‖u‖ < ‖u+h • ∑ i,S.b i • P δ i‖) ∧
    ((L:ℝ)+(Fintype.card (Fin (n+1)) : ℝ)*(2*(L:ℝ)*δ^2)*((K:ℝ)/(δ*R₀)) +
      (CT:ℝ)*(2*(δ*B₀)+(Fintype.card (Fin (n+1)) : ℝ)*(2*(L:ℝ)*δ^2)) +
      (δ^2*Q)*(1+2*(K:ℝ)/(δ*R₀)) < Λ) ∧
    δ*B₀ < Λ ∧ δ*R₀ < 1/4 ∧ ∀ i, ‖X δ i-u‖ < b/2 := by
    filter_upwards [hev,hQev,mem_nhdsWithin_of_mem_nhds hBsmall,
      mem_nhdsWithin_of_mem_nhds hRsmall,mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hXsmall)]
      with δ hh hg hbs hrs hxs
    exact ⟨hh,hg.2,hbs,hrs,hxs⟩
  obtain ⟨δ,⟨hδ,hP,hnear,hdiss,hsep,hpair,hgrowth⟩,hQδ,hBδ,hRδ,hXδ⟩ := hall.exists
  let B := δ*B₀
  let rs := δ*R₀
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrs : 0 < rs := by dsimp [rs]; positivity
  have hn (i : Fin (n+1)) : ‖X δ i‖ ≤ 5/4 := by
    have ht := norm_add_le (X δ i-u) u
    rw [sub_add_cancel,hu,← dist_eq_norm] at ht
    linarith [hnear i]
  have hmin (i : Fin (n+1)) : (1:ℝ)/2 ≤ ‖X δ i‖^2 := by
    have ht := norm_add_le (u-X δ i) (X δ i)
    rw [sub_add_cancel,hu,← dist_eq_norm,dist_comm u] at ht
    have h' : (3:ℝ)/4 ≤ ‖X δ i‖ := by linarith [hnear i]
    nlinarith
  have hsum : (∑ i, -⟪X δ i,P δ i⟫_ℝ/‖X δ i‖^2) ≤ δ^2*Q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hdiss,div_le_iff₀ (by linarith [hmin i] : 0 < ‖X δ i‖^2)]
    have hq0 : 0 ≤ δ^2*(-r i) := mul_nonneg (sq_nonneg _) (by linarith [hr i])
    nlinarith [mul_nonneg hq0 (show 0 ≤ ‖X δ i‖^2-1/2 by linarith [hmin i])]
  have hspent :
      (L:ℝ)+(Fintype.card (Fin (n+1)) : ℝ)*(2*(L:ℝ)*δ^2)*((K:ℝ)/rs) +
      (CT:ℝ)*(2*B+(Fintype.card (Fin (n+1)) : ℝ)*(2*(L:ℝ)*δ^2)) +
      (∑ i, -⟪X δ i,P δ i⟫_ℝ/‖X δ i‖^2)*(1+2*(K:ℝ)/rs) ≤ Λ := by
    refine (add_le_add_left (mul_le_mul_of_nonneg_right hsum (by positivity)) _).trans ?_
    exact hQδ.le
  obtain ⟨a,ha,hab,hSites⟩ := inner_shell_avoids_all_nonzero_finite_sites (X δ) u b hb (fun i => (hXδ i).le)
  let τ (i : Fin (n+1)) := S.c i*h
  have hc₀ : τ 0=0 := by simp [τ,S,prependGround]
  have hY₀ : X δ 0=u := by simp [X,witnessState,S,prependGround]
  have hP₀ : P δ 0=0 := by
    dsimp only [P]
    rw [witnessSlope,radialAmplitude]
    simp [hp₀,hr₀,dissNumerator,rayStageVec,S,prependGround]
  obtain ⟨g,hgs,hgsem,hgmatch,hgu,hgLip⟩ := exact_slices_at_all_stage_times (MeasureTheory.volume : Measure H)
    u hu CT hC τ (X δ) (P δ) 0 hc₀ hY₀ hP₀ L B rs 2 (δ^2) Λ hB hrs (by norm_num) (sq_pos_of_pos hδ)
    (fun i => (hnear i).le) (fun i => by linarith [hn i]) (fun i j h he => hsep i j he (by simpa only [zero_add,τ] using h))
    hP (fun i => by rw [hdiss]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hr i))
    (fun i j h => hpair i j (by simpa only [zero_add,τ] using h)) ψ rfl K hψ hspent
  have hTimes' : ∀ s t : Set.range τ, s ≠ t → rt ≤ dist (s:ℝ) (t:ℝ) := by
    intro s t hst
    obtain ⟨i,hi⟩ := s.property
    obtain ⟨j,hj⟩ := t.property
    rw [← hi,← hj]
    apply hTimes
    intro he
    apply hst
    exact Subtype.ext (hi.symm.trans ((show τ i=τ j by simp [τ,S,he]).trans hj))
  obtain ⟨F,hFs,hFm,hFsem,hFB,hFL,hFzero⟩ := build_supported_level_from_exact_slices
    τ (X δ) (P δ) u g hgs hgsem hgmatch hgu Λ B a b rt hΛ.le hB ha hb hb₂ hrt hgLip
    (fun i => by simpa only [dist_eq_norm] using (hnear i).le) hP
    (fun i _ => hSites i) ψ rfl rfl K hψ φ rfl KT hφ hTimes'
  have hFc (t : ℝ) (x : H) (hz : (t,x) ∉ C) : F (t,x)=0 := by
    apply hFzero
    intro s
    by_cases hx : 1/2 ≤ ‖x-u‖
    · exact Or.inr (Or.inl hx)
    · left
      have ht : ¬ |t| ≤ capT := by
        intro h
        apply hz
        exact ⟨abs_le.mp h, by simpa [Metric.mem_closedBall,dist_eq_norm] using (le_of_lt (lt_of_not_ge hx))⟩
      obtain ⟨i,hi⟩ := s.property
      have hd := abs_sub_abs_le_abs_sub t (s:ℝ)
      rw [Real.dist_eq]
      have hs : |(s:ℝ)|+rt≤capT := by rw [← hi]; exact htimeBound i
      linarith [lt_of_not_ge ht]
  obtain ⟨hSup,hLip⟩ := hLev B hB hBδ.le
  change ∃ W : SpatiallySeparatedRKLevel S u h rt α C, W.b < cap
  refine ⟨⟨a,b,ha,hab.le,X δ,P δ,F,hFs.of_le (by simp),?_,?_,?_,hFsem,?_,
    fun i => rfl,hFm,hgrowth,?_⟩,hbcap⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact (hFL x y).trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg _))
  · intro p
    exact (hFB p.1 p.2).trans hSup
  · intro p hp
    exact hFc p.1 p.2 hp
  · intro i
    exact (hSites i).imp_right (fun h => ⟨by linarith [h.1],by linarith [h.2]⟩)
  · intro t x hv
    apply hFzero
    intro s
    obtain ⟨i,hi⟩ := s.property
    rw [← hi]
    rcases hv i with r' | ⟨hci,hx⟩
    · exact Or.inl r'
    · exact Or.inr (Or.inr ⟨by simp [τ,hci],hx⟩)

end
end RKUniform


namespace RKUniform
open RKCertificateDual RKExactExtension
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace ContDiff NNReal
noncomputable section
variable {n : ℕ}

theorem classical_five_one_fixed_semibounded_field
    (A : Tableau n) (ho : classicalOrderAtLeastFivePlane A) (lim : ℝ≥0) (hLim0 : 0 < (lim:ℝ)) :
    ∃ (m : ℕ) (_ : m ≤ n),
    let H := EuclideanSpace ℝ (Option (Fin m))
    ∃ (u : H) (f : ℝ × H → H) (h : ℕ → ℝ),
      ‖u‖=1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ LipschitzWith lim f ∧
      (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧ f (0,u)=0 ∧
      (∀ k, 0 < h k) ∧ StrictAnti h ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ k, ‖u‖^2 < ‖step A 0 (h k) u (fun t x => f (t,x))‖^2 := by
  classical
  obtain ⟨m,hm,C,hred,hground,horder,hStep⟩ := exists_reduced_ground_order A ho
  let H := EuclideanSpace ℝ (Option (Fin m))
  borelize H
  let u : H := canonicalGroundUnit (Fin m)
  let S := prependGround C
  let T := Set.range S.c
  letI : Fintype T := (Set.finite_range S.c).fintype
  obtain ⟨e,he,hSep⟩ := exists_separation_radius (fun t : T => (t:ℝ)) Subtype.val_injective
  let M : ℝ := 1+∑ i, |S.c i|
  have hM : 0 < M := by dsimp [M]; positivity
  have hMbound (i : Fin (m+1)) : |S.c i| ≤ M := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (S.c j))
      (Finset.mem_univ i)
    dsimp [M]; linarith
  have hDist (i j : Fin (m+1)) (hij : S.c i ≠ S.c j) : e ≤ dist (S.c i) (S.c j) := by
    let a : T := ⟨S.c i,Set.mem_range_self i⟩
    let b : T := ⟨S.c j,Set.mem_range_self j⟩
    have hab : a≠b := fun h => hij (congrArg Subtype.val h)
    have hd := hSep a b hab
    change _ ≤ dist (S.c i) (S.c j) at hd
    linarith
  have hcz : S.c 0=0 := rfl
  have hmarg (i : Fin (m+1)) (hi : S.c i ≠ 0) : e ≤ |S.c i| := by
    have hh := hDist i 0 (by simpa [hcz] using hi)
    simpa [hcz,Real.dist_eq] using hh
  let q : ℝ := min (1/2) (e/(4*M))
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hq₁ : q < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hqS : M*q ≤ e/4 := by
    have hqle : q ≤ e/(4*M) := min_le_right _ _
    calc
      _ ≤ M*(e/(4*M)) := mul_le_mul_of_nonneg_left hqle hM.le
      _ = _ := by field_simp [ne_of_gt hM] <;> ring
  let h (k : ℕ) := q^k
  let r (k : ℕ) := (e/4)*h k
  have hpos (k : ℕ) : 0 < h k := by dsimp [h]; positivity
  have hrpos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  obtain ⟨hanti,htend,hWindow⟩ :=
    geometric_nodes_cross_window S.c e M q he hM hq hq₁ hqS hmarg hMbound
  have hInit (j : ℕ) (i : Fin (m+1)) (hi : S.c i ≠ 0) :
      r j ≤ dist 0 (S.c i*h j) := by
    have hh := hWindow j (j+1) (by omega) i 0 hi
    simpa [hcz,r,h] using hh
  have htime (k : ℕ) (i j : Fin (m+1)) (hij : S.c i≠S.c j) :
      r k ≤ dist (S.c i*h k) (S.c j*h k) := by
    rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (hpos k)]
    apply mul_le_mul_of_nonneg_right _ (hpos k).le
    have hd := hDist i j hij
    rw [Real.dist_eq] at hd
    linarith
  let capT := M+e/4
  have htimeBound (k : ℕ) (i : Fin (m+1)) : |S.c i*h k|+r k ≤ capT := by
    have hh : h k ≤ 1 := by
      have hh' := hanti.antitone (Nat.zero_le k)
      simpa [h] using hh'
    have hb₁ : |S.c i*h k| ≤ M := by
      rw [abs_mul,abs_of_pos (hpos k)]
      exact ((mul_le_mul_of_nonneg_right (hMbound i) (hpos k).le).trans
        (by simpa using mul_le_mul_of_nonneg_left hh hM.le))
    have hb₂ : r k ≤ e/4 := by
      dsimp [r]
      simpa using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ e/4)
    exact add_le_add hb₁ hb₂
  let α (k : ℕ) : ℝ≥0 := ⟨(lim:ℝ)/4*((1/2:ℝ)^k),by positivity⟩
  have hα (k : ℕ) : 0 < (α k:ℝ) := by dsimp [α]; positivity
  have hsum : Summable (fun k => (α k : ℝ)) := by
    exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left _
  have hsumLe : (∑' k, (α k : ℝ)) ≤ (lim : ℝ) := by
    change (∑' k : ℕ, (lim:ℝ)/4*((1/2:ℝ)^k)) ≤ (lim:ℝ)
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
    linarith
  let B : Set (ℝ × H) := Icc (-capT) capT ×ˢ closedBall u (1/2)
  have hB : IsCompact B := IsCompact.prod isCompact_Icc (isCompact_closedBall _ _)
  have hBuild (k : ℕ) (cap : ℝ) (hc : 0 < cap) :
      ∃ W : SpatiallySeparatedRKLevel S u (h k) (r k) (α k) B, W.b < cap :=
    construct_one_supported_anchored_RK_level C hred hground horder (h k) (r k) cap capT
      (hpos k) (hrpos k) hc (α k) (hα k) (htime k) (htimeBound k)
  obtain ⟨f,hfs,hfc,hfl,hsem,hf0,hGrowth⟩ :=
    glue_nested_supported_RK_levels S u h r α lim B hB hsum hsumLe hWindow hInit hBuild
  obtain ⟨_,hu,_,_⟩ :=
    gram_with_canonical_unit_of_psd (0 : Matrix (Fin m) (Fin m) ℝ) Matrix.PosSemidef.zero
  refine ⟨m,hm,u,f,h,hu,hfs,hfc,hfl,hsem,hf0,hpos,hanti,htend,?_⟩
  intro k
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  have hh := hGrowth k
  rw [show step S 0 (h k) u (fun t x => f (t,x)) =
      step C 0 (h k) u (fun t x => f (t,x)) from prependGround_step C _ _ _ _,
    hStep H 0 (h k) u (fun t x => f (t,x)) hf0] at hh
  exact hh

end
end RKUniform
