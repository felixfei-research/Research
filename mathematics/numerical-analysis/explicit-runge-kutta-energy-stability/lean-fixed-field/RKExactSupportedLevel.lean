import RKOptionalExactSlice
import RKExactJointLevel

namespace RKExactExtension
open scoped ContDiff NNReal InnerProductSpace
open Set Metric
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem radial_window_scaled (ψ : ContDiffBump (0:H))
    (hIn : ψ.rIn = 1/2) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ) (u : H) (r : ℝ) (hr : 0 < r) :
    ∃ φ : H → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, ‖x-u‖ ≤ r/2 → φ x=1) ∧ (∀ x, r ≤ ‖x-u‖ → φ x=0) ∧
      ∀ x y, |φ x-φ y| ≤ ((K:ℝ)/r)*‖x-y‖ := by
  let φ := bumpAtScale ψ r u
  refine ⟨φ,ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)),
    fun x => ⟨ψ.nonneg,ψ.le_one⟩,?_,?_,?_⟩
  · intro x hx
    apply ψ.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,hIn,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul,div_le_iff₀ hr]
    exact hx.trans_eq (by ring)
  · intro x hx
    apply ψ.zero_of_le_dist
    rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul,le_div_iff₀ hr,one_mul]
    exact hx
  · intro x y
    have ht := hψ.dist_le_mul (r⁻¹ • (x-u)) (r⁻¹ • (y-u))
    rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at ht
    change |φ x-φ y| ≤ _ at ht
    exact ht.trans (le_of_eq (by ring))

theorem clip_exact_spatial_slice
    (g : H → H) (u : H) (Λ B : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (gs : ContDiff ℝ ∞ g) (hgv : ∀ x y, ‖g x-g y‖ ≤ Λ*‖x-y‖)
    (hgs : ∀ x, ⟪x,g x⟫_ℝ ≤ 0)
    (ψ : ContDiffBump (0:H)) (hIn : ψ.rIn = 1/2) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (anchorShell : Option (ℝ × ℝ))
    (hShell : ∀ a b, anchorShell = some (a,b) → 0 < a ∧ 0 < b ∧ b ≤ 1/2 ∧ g u=0)
    (hnear : ∃ x₀, ‖x₀-u‖ ≤ 1/4 ∧ ‖g x₀‖ ≤ B) :
    ∃ v : H → H, ContDiff ℝ ∞ v ∧ (∀ x, ⟪x,v x⟫_ℝ ≤ 0) ∧
      (∀ x, 1/2 ≤ ‖x-u‖ → v x=0) ∧
      (∀ x, ‖v x‖ ≤ B+Λ) ∧
      (∀ x y, ‖v x-v y‖ ≤
        ((1+(K:ℝ))^2*Λ+2*(K:ℝ)*(B+Λ/4))*‖x-y‖) ∧
      (anchorShell = none → ∀ x, ‖x-u‖ ≤ 1/4 → v x=g x) ∧
      (∀ a b, anchorShell=some (a,b) →
        (∀ x, 2*a ≤ ‖x-u‖ → ‖x-u‖ ≤ b/2 → v x=g x) ∧
        (∀ x, ‖x-u‖ ≤ a ∨ b ≤ ‖x-u‖ → v x=0)) := by
  classical
  cases ho : anchorShell with
  | none =>
    obtain ⟨φ,hs,hφ,hφone,hφzero,hφlip⟩ := radial_window_scaled ψ hIn hOut K hψ u (1/2) (by norm_num)
    let v (x : H) := φ x • g x
    have hgU : ‖g u‖ ≤ B+Λ/4 := by
      obtain ⟨x₀,hx,hg⟩ := hnear
      have hu := hgv u x₀
      rw [norm_sub_rev u] at hu
      have ht := norm_add_le (g u-g x₀) (g x₀)
      rw [sub_add_cancel] at ht
      have hc := mul_le_mul_of_nonneg_left hx hΛ
      linarith
    have hd (x y : H) : ‖(g x-g u)-(g y-g u)‖ ≤ Λ*‖x-y‖ := by
      rw [sub_sub_sub_cancel_right]
      exact hgv x y
    have hla := multiply_cutoff_at_anchor (fun x => g x-g u) φ u Λ K (1/2) hΛ K.2
      (by norm_num) (sub_self _) hd hφ hφlip
      (fun x y hx hy => (hφzero x hx).trans (hφzero y hy).symm)
    refine ⟨v,hs.smul gs,?_,?_,?_,?_,?_,?_⟩
    · intro x
      rw [show v x=φ x • g x from rfl,real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (hφ x).1 (hgs x)
    · intro x hx
      simp [v,hφzero x hx]
    · intro x
      by_cases hx : (1:ℝ)/2 ≤ ‖x-u‖
      · simp [v,hφzero x hx,add_nonneg hB hΛ]
      · have hb := (hgv x u).trans
          (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hx)) hΛ)
        have ht := norm_add_le (g x-g u) (g u)
        rw [sub_add_cancel] at ht
        dsimp [v]
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ x).1]
        refine (mul_le_mul_of_nonneg_right (hφ x).2 (norm_nonneg _)).trans ?_
        linarith
    · intro x y
      have hdiff : v x-v y =
          (φ x • (g x-g u)-φ y • (g y-g u))+(φ x-φ y) • g u := by
        simp [v,smul_sub,sub_smul] <;> abel
      rw [hdiff]
      have he : ‖(φ x-φ y) • g u‖ ≤ (2*(K:ℝ)*(B+Λ/4))*‖x-y‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul (hφlip x y) hgU (norm_nonneg _) (by positivity)).trans
          (le_of_eq (by ring))
      refine (norm_add_le _ _).trans ((add_le_add (hla x y) he).trans ?_)
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply add_le_add_right
      rw [show (1+(K:ℝ))^2*Λ = (Λ+(K:ℝ)*Λ)+((K:ℝ)*Λ+(K:ℝ)^2*Λ) by ring]
      exact le_add_of_nonneg_right (add_nonneg (mul_nonneg K.2 hΛ) (mul_nonneg (sq_nonneg _) hΛ))
    · intro _ x hx
      simp [v,hφone x (by linarith)]
    · intro a b h
      simp [ho] at h
  | some s =>
    obtain ⟨a,b⟩ := s
    obtain ⟨ha,hb,hb₂,hgu⟩ := hShell a b ho
    obtain ⟨φ,hφs,hφ,hφone,hφzero,hφlip⟩ := radial_window_scaled ψ hIn hOut K hψ u (2*a) (by positivity)
    obtain ⟨χ,hχs,hχ,hχone,hχzero,hχlip⟩ := radial_window_scaled ψ hIn hOut K hψ u b hb
    let w (x : H) := (1-φ x) • g x
    let v (x : H) := χ x • w x
    have hwa : w u=0 := by simp [w,hgu]
    have hwLip : ∀ x y, ‖w x-w y‖ ≤ (Λ+(K:ℝ)*Λ)*‖x-y‖ := by
      apply multiply_cutoff_at_anchor g (fun x => 1-φ x) u Λ K (2*a)
        hΛ K.2 (by positivity) hgu hgv
      · intro x
        exact ⟨sub_nonneg.mpr (hφ x).2,sub_le_self _ (hφ x).1⟩
      · intro x y
        rw [show 1-φ x-(1-φ y) = -(φ x-φ y) by ring,abs_neg]
        exact hφlip x y
      · intro x y hx hy
        rw [hφzero x hx,hφzero y hy]
    have hws : ∀ x, ⟪x,w x⟫_ℝ ≤ 0 := by
      intro x
      rw [show w x=(1-φ x) • g x from rfl,real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hφ x).2) (hgs x)
    have hvl := multiply_cutoff_at_anchor w χ u (Λ+(K:ℝ)*Λ) K b (by positivity) K.2 hb
      hwa hwLip hχ hχlip (fun x y hx hy => (hχzero x hx).trans (hχzero y hy).symm)
    refine ⟨v,hχs.smul ((contDiff_const.sub hφs).smul gs),?_,?_,?_,?_,?_,?_⟩
    · intro x
      rw [show v x=χ x • w x from rfl,real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (hχ x).1 (hws x)
    · intro x hx
      simp [v,hχzero x (hb₂.trans hx)]
    · intro x
      by_cases hx : b ≤ ‖x-u‖
      · simp [v,hχzero x hx,add_nonneg hB hΛ]
      · have hgB := ((show ‖g x‖ ≤ Λ*‖x-u‖ by simpa [hgu] using hgv x u)).trans
          (mul_le_mul_of_nonneg_left ((le_of_lt (lt_of_not_ge hx)).trans hb₂) hΛ)
        dsimp [v,w]
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (hχ x).1,abs_of_nonneg (sub_nonneg.mpr (hφ x).2)]
        have hbnd : (1-φ x)*‖g x‖ ≤ ‖g x‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (sub_le_self 1 (hφ x).1) (norm_nonneg (g x))
        have h1 := mul_le_mul_of_nonneg_right (hχ x).2 (mul_nonneg (sub_nonneg.mpr (hφ x).2) (norm_nonneg (g x)))
        linarith
    · intro x y
      refine (hvl x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have he : Λ + (K:ℝ)*Λ + (K:ℝ)*(Λ+(K:ℝ)*Λ) = (1+(K:ℝ))^2*Λ := by ring
      rw [he]
      exact le_add_of_nonneg_right (by positivity)
    · intro h
      simp [ho] at h
    · intro a' b' ht
      have he : (a,b)=(a',b') := Option.some.inj ht
      cases he
      constructor
      · intro x hi ho'
        simp [v,w,hφzero x hi,hχone x ho']
      · intro x hx
        rcases hx with ha' | hb'
        · have hp : φ x=1 := hφone x (by linarith)
          simp [v,w,hp]
        · simp [v,hχzero x hb']

end
end RKExactExtension


namespace RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set MeasureTheory Metric
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem build_supported_level_from_exact_slices
    {I : Type*} [Fintype I] (τ : I → ℝ) (p q : I → H) (u : H)
    (g : Set.range τ → H → H)
    (hg : ∀ t, ContDiff ℝ ∞ (g t)) (hsem : ∀ t x, ⟪x,g t x⟫_ℝ ≤ 0)
    (hmatch : ∀ i, g ⟨τ i,Set.mem_range_self i⟩ (p i) = q i)
    (hgu : ∀ t : Set.range τ, (t:ℝ)=0 → g t u=0)
    (Λ B a b r : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b) (hb₂ : b ≤ 1/2) (hr : 0 < r)
    (hLip : ∀ t x y, ‖g t x-g t y‖ ≤ Λ*‖x-y‖)
    (hNear : ∀ i, ‖p i-u‖ ≤ 1/4) (hdata : ∀ i, ‖q i‖ ≤ B)
    (hAnchorSites : ∀ i, τ i=0 → p i=u ∨ (2*a ≤ ‖p i-u‖ ∧ ‖p i-u‖ ≤ b/2))
    (ψ : ContDiffBump (0:H)) (hIn : ψ.rIn = 1/2) (hOut : ψ.rOut=1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (φ : ContDiffBump (0:ℝ)) (hφOut : φ.rOut=1) (KT : ℝ≥0) (hφ : LipschitzWith KT φ)
    (hTimes : ∀ s t : Set.range τ, s ≠ t → r ≤ dist (s:ℝ) (t:ℝ)) :
    ∃ F : ℝ × H → H, ContDiff ℝ ∞ F ∧
      (∀ i, F (τ i,p i)=q i) ∧ (∀ t x, ⟪x,F (t,x)⟫_ℝ ≤ 0) ∧
      (∀ t x, ‖F (t,x)‖ ≤ (Fintype.card I : ℝ)*(B+Λ)) ∧
      (∀ x y, ‖F x-F y‖ ≤ (Fintype.card I : ℝ)*
        ((1+(K:ℝ))^2*Λ+2*(K:ℝ)*(B+Λ/4)+((KT:ℝ)/r)*(B+Λ))*‖x-y‖) ∧
      (∀ t x, (∀ i : Set.range τ, r ≤ dist t (i:ℝ) ∨
          1/2 ≤ ‖x-u‖ ∨ ((i:ℝ)=0 ∧ (‖x-u‖ ≤ a ∨ b ≤ ‖x-u‖))) → F (t,x)=0) := by
  classical
  let T := Set.range τ
  letI : Fintype T := (Set.finite_range τ).fintype
  have hcard : (Fintype.card T : ℝ) ≤ (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_le_of_surjective (fun i : I => (⟨τ i,Set.mem_range_self i⟩ : T))
      (fun t => by obtain ⟨j,hj⟩ := t.property; exact ⟨j,Subtype.ext hj⟩)
  let C := (1+(K:ℝ))^2*Λ+2*(K:ℝ)*(B+Λ/4)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv (t : T) : ∃ v : H → H, ContDiff ℝ ∞ v ∧ (∀ x, ⟪x,v x⟫_ℝ ≤ 0) ∧
      (∀ x, 1/2 ≤ ‖x-u‖ → v x=0) ∧ (∀ x, ‖v x‖≤B+Λ) ∧
      (∀ x y, ‖v x-v y‖ ≤ C*‖x-y‖) ∧
      (∀ i, τ i=(t:ℝ) → v (p i)=q i) ∧
      ((t:ℝ)=0 → ∀ x, ‖x-u‖ ≤ a ∨ b ≤ ‖x-u‖ → v x=0) := by
    obtain ⟨i,hi⟩ := t.property
    have he : (⟨τ i,Set.mem_range_self i⟩ : T)=t := Subtype.ext hi
    have hnear : ∃ x, ‖x-u‖ ≤ 1/4 ∧ ‖g t x‖ ≤ B :=
      ⟨p i,hNear i,by rw [← he,hmatch]; exact hdata i⟩
    by_cases ht : (t:ℝ)=0
    · obtain ⟨v,hs,hvsem,hvout,hvB,hvLip,_,hvA⟩ := clip_exact_spatial_slice
        (g t) u Λ B hΛ hB (hg t) (hLip t) (hsem t) ψ hIn hOut K hψ (some (a,b))
        (fun aa bb hab => by
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hab)
          exact ⟨ha,hb,hb₂,hgu t ht⟩) hnear
      obtain ⟨hmid,hout⟩ := hvA a b rfl
      refine ⟨v,hs,hvsem,hvout,hvB,hvLip,?_,fun _ => hout⟩
      intro j hj
      have htj : (⟨τ j,Set.mem_range_self j⟩ : T)=t := Subtype.ext hj
      have hgq := hmatch j
      rw [htj] at hgq
      rcases hAnchorSites j (hj.trans ht) with h | ⟨hm₁,hm₂⟩
      · have hq0 : q j=0 := by rw [← hgq,h,hgu t ht]
        rw [hq0,h]
        exact hout u (Or.inl (by simpa using ha.le))
      · exact (hmid (p j) hm₁ hm₂).trans hgq
    · obtain ⟨v,hs,hvsem,hvout,hvB,hvLip,hvA,_⟩ := clip_exact_spatial_slice
        (g t) u Λ B hΛ hB (hg t) (hLip t) (hsem t) ψ hIn hOut K hψ none
        (fun _ _ h => by simp at h) hnear
      refine ⟨v,hs,hvsem,hvout,hvB,hvLip,?_,fun h => (ht h).elim⟩
      intro j hj
      have htj : (⟨τ j,Set.mem_range_self j⟩ : T)=t := Subtype.ext hj
      exact (hvA rfl (p j) (hNear j)).trans (htj ▸ hmatch j)
  choose v hs hvs hvo hVB hVL hMatch hVzero using hv
  obtain ⟨F,hF,hFmatch,hFsem,hFB,hFL,hFzero⟩ := smooth_exact_level_with_joint_bound
    (fun t : T => (t:ℝ)) v φ r C (B+Λ) KT hr hC (add_nonneg hB hΛ) hφOut hφ hTimes hs hvs hVB hVL
  refine ⟨F,hF,?_,hFsem,?_,?_,?_⟩
  · intro i
    exact (hFmatch ⟨τ i,Set.mem_range_self i⟩ (p i)).trans (hMatch _ i rfl)
  · intro t x
    exact (hFB t x).trans (mul_le_mul_of_nonneg_right hcard (add_nonneg hB hΛ))
  · intro x y
    exact (hFL x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (by positivity)) (norm_nonneg _))
  · intro t x h
    apply hFzero
    intro i
    rcases h i with h | h | ⟨h,hx⟩
    · exact Or.inl h
    · exact Or.inr (hvo i x h)
    · exact Or.inr (hVzero i h x hx)

end
end RKExactExtension
