import RKGroundReduction
import RKAnchoredStrictGram
import RKUniformOrderFiveCertificate
import RKGramDual
open Filter Set
open scoped Matrix BigOperators InnerProductSpace
namespace RKUniform
open RKCertificateDual
noncomputable section
theorem certificate_from_nonnegative_gram_generic
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I I ℝ) (hmSymm : Mᵀ=M) (Q₀ : J → Matrix I I ℝ)
    (hqSymm : ∀ e, (Q₀ e)ᵀ=Q₀ e)
    (G₀ : Matrix I I ℝ) (hp : G₀.PosSemidef)
    (hstrict : ∀ e, 0 < frobenius (Q₀ e) G₀)
    (h : ∀ G : Matrix I I ℝ, G.PosSemidef →
      (∀ e, 0 ≤ frobenius (Q₀ e) G) → 0 ≤ frobenius M G) :
    ∃ γ : J → ℝ, (∀ e, 0 ≤ γ e) ∧
      (Matrix.of (fun i j : I => M i j - ∑ e, γ e * Q₀ e i j)).PosSemidef := by
  classical
  let P : Set (Flat (I)) := psdFlat
  let Q (e : J) := flatten (Q₀ e)
  let ℓ : Flat (I) →L[ℝ] ℝ := innerSL ℝ (flatten G₀)
  have hzero : 0 ∈ P := Matrix.PosSemidef.zero
  have hadd (a) (ha : a∈P) (b) (hb : b∈P) : a+b∈P := by
    exact Matrix.PosSemidef.add ha hb
  have hsmul (t : ℝ) (ht : 0 ≤ t) (a) (ha : a∈P) : t • a∈P := by
    exact Matrix.PosSemidef.smul ha ht
  have hℓ (a : Flat (I)) (ha : a∈P) : 0 ≤ ℓ a := by
    change 0 ≤ ⟪flatten G₀,a⟫_ℝ
    rw [← flatten_unflatten a, frobenius_flat]
    exact frob_psd_nonneg G₀ (unflatten a) hp ha
  have hQ (e) : 0 < ℓ (Q e) := by
    change 0 < ⟪flatten G₀,flatten (Q₀ e)⟫_ℝ
    rw [frobenius_flat,frobenius_comm]
    exact hstrict e
  have hm : flatten (M)∈sumCone P Q := by
    apply (sumCone_dual_criterion P Q isClosed_psdFlat hzero hadd hsmul ℓ hℓ hQ _).mpr
    intro f hf hg
    let W := unflatten ((InnerProductSpace.toDual ℝ (Flat (I))).symm f)
    let G := symmPart W
    have hEq (S : Matrix (I) (I) ℝ) (hs : Sᵀ=S) : f (flatten S) = frobenius S G := by
      have hu : ((InnerProductSpace.toDual ℝ (Flat (I))).symm f) = flatten W :=
        (flatten_unflatten _).symm
      rw [← InnerProductSpace.toDual_symm_apply,hu,frobenius_flat,frobenius_comm W,
        ← frob_symmPart_right S W hs]
    have hP' (S : Matrix (I) (I) ℝ) (hs : S.PosSemidef) : 0 ≤ frobenius S G := by
      have ht : Sᵀ=S := by simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hs.isHermitian
      rw [← hEq _ ht]
      exact hf (flatten S) hs
    have hG : G.PosSemidef := psd_dual_from_outer G (symmPart_isSymm _) hP'
    have hq (e) : 0 ≤ frobenius (Q₀ e) G := by
      rw [← hEq _ (hqSymm e)]
      exact hg e
    rw [hEq _ (hmSymm)]
    exact h G hG hq
  obtain ⟨S,hS,γ,hγ,he⟩ := hm
  refine ⟨γ,hγ,?_⟩
  have hmat : (Matrix.of (fun i j : I => M i j - ∑ e, γ e * Q₀ e i j)) = unflatten S := by
    ext i j
    have hEq := congrArg (EuclideanSpace.proj (i,j)) he
    rw [map_add,map_sum] at hEq
    simp_rw [map_smul,smul_eq_mul] at hEq
    change M i j = S (i,j)+∑ e,γ e*Q₀ e i j at hEq
    change M i j-∑ e,γ e*Q₀ e i j=S (i,j)
    linarith
  rw [hmat]
  exact hS

end
end RKUniform

namespace RKUniform
open scoped BigOperators InnerProductSpace Matrix
open RKCertificateDual
noncomputable section
variable {n : ℕ}

def anchoredQ (A : Tableau n) (ρ : ℝ) (e : Edges (prependGround A)) : Matrix (Fin n) (Fin n) ℝ :=
  (q (prependGround A) ρ e).submatrix Fin.succ Fin.succ

theorem anchoredQ_frob_gram
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Tableau n) (ρ : ℝ) (e : Edges (prependGround A)) (p : Fin n → E) :
    frobenius (anchoredQ A ρ e) (gram p) =
      pairing (q (prependGround A) ρ e) (Fin.cases 0 p) := by
  rw [frobenius_gram_pairing]
  unfold pairing
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, inner_zero_left, mul_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp [anchoredQ]


theorem prependGround_row_sums
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Tableau n) (p : Fin n → E) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), (prependGround A).a i j • (Fin.cases (motive := fun _ : Fin (n+1) => E) 0 p j)) =
      Fin.cases (motive := fun _ : Fin (n+1) => E) 0 (fun k : Fin n => ∑ j : Fin n, A.a k j • p j) i := by
  induction i using Fin.cases with
  | zero => simp [prependGround]
  | succ i => rw [Fin.sum_univ_succ]; simp [prependGround]

theorem anchored_q_strict_for_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Tableau n) (p : Fin n → E) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ∀ i, A.c i = 0 →
       dist (p i) 0 < ρ*dist (∑ j,A.a i j • p j) 0)
    (hh : ∀ i j, i ≠ j → A.c i = A.c j →
       dist (p i) (p j) <
         ρ*dist (∑ l,A.a i l • p l) (∑ l,A.a j l • p l)) :
    ∀ e, 0 < frobenius (anchoredQ A ρ e) (gram p) := by
  intro e
  let Z := fun i => ∑ j,A.a i j • p j
  let z : Fin (n+1) → E := Fin.cases 0 Z
  let v : Fin (n+1) → E := Fin.cases 0 p
  have hdist (i j : Fin (n+1)) (hij : i ≠ j)
      (hc : (prependGround A).c i = (prependGround A).c j) :
      dist (v i) (v j) < ρ*dist (z i) (z j) := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      exact (by simpa [v,z,Z,dist_comm] using ha j hc.symm)
    · rename_i i
      exact ha i hc
    · rename_i i j
      exact hh i j (fun hij' => hij (congrArg Fin.succ hij')) hc
  have hdifference :
      (∑ j, rowDiff (prependGround A) e j • v j) = z e.val.1-z e.val.2 := by
    simp only [rowDiff,sub_smul,Finset.sum_sub_distrib]
    rw [prependGround_row_sums A p,prependGround_row_sums A p]
  rw [anchoredQ_frob_gram]
  change 0 < pairing (q (prependGround A) ρ e) v
  rw [q_pairing,hdifference]
  have h := hdist e.val.1 e.val.2 (ne_of_lt e.property.1) e.property.2
  rw [dist_eq_norm,dist_eq_norm] at h
  have hp : 0 < (ρ*‖z e.val.1-z e.val.2‖)^2-‖v e.val.1-v e.val.2‖^2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr h)
  simpa [mul_pow,v] using hp

def groundSelector (n : ℕ) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  fun i j => if i.succ = j then 1 else 0

theorem grounded_matrix_lift_posSemidef (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) :
    ((groundSelector n)ᴴ * S * groundSelector n).PosSemidef :=
  hS.conjTranspose_mul_mul_same (groundSelector n)

theorem grounded_matrix_lift_entries (S : Matrix (Fin n) (Fin n) ℝ) :
    (groundSelector n)ᴴ * S * groundSelector n =
      fun i j => Fin.cases 0 (fun k => Fin.cases 0 (S k) j) i := by
  classical
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [groundSelector, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem ground_mask_lift (A : Tableau n) (ρ : ℝ) (γ : Edges (prependGround A) → ℝ) :
    (sentinelMask5 (some (0 : Fin (n+1)))) *
      (certificate (prependGround A) ρ γ) *
      (sentinelMask5 (some (0 : Fin (n+1)))) =
    (groundSelector n)ᴴ *
      (Matrix.of (fun i j : Fin n => uniformM A i j - ∑ e, γ e * anchoredQ A ρ e i j)) *
      groundSelector n := by
  rw [grounded_matrix_lift_entries]
  have hzs (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [sentinelMask5,Matrix.diagonal_mul,Matrix.mul_diagonal,certificate,Matrix.of_apply,
      anchoredQ,uniformM,prependGround,m,hzs]

theorem exists_strict_anchored_instability_data
    (A : Tableau n) (hred : ReducedKeys A) (ha : ∀ i, A.c i = 0 → A.a i ≠ 0)
    (ho : orderFiveZeroStartPlane A) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧
      (∀ e, 0 < frobenius (anchoredQ A ρ e) G) ∧
      ∃ r : Fin n → ℝ, (∀ i, r i ≤ 0) ∧
      0 < 2*(∑ i,A.b i*r i)-frobenius (uniformM A) G := by
  classical
  obtain ⟨p,_,hp0,hp⟩ := strict_stage_witness_with_zero_sample
    (H:=EuclideanSpace ℝ (Fin n)) A hred ρ hρ ha (by simp)
  let G₀ := gram p
  have hG₀ : G₀.PosSemidef := gram_psd p
  have hStrict := anchored_q_strict_for_witness A p ρ hρ hp0 hp
  by_contra! hNo
  have hb (i : Fin n) : 0 ≤ A.b i := by
    by_contra! hbi
    let s : ℝ := (|frobenius (uniformM A) G₀|+1)/A.b i
    have hn : s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hbi.le
    let r (j : Fin n) := if j=i then s else 0
    have hr (j) : r j≤0 := by dsimp [r]; split_ifs <;> simp [hn]
    have he : (∑ j,A.b j*r j) = A.b i*s := by simp [r,mul_ite]
    have hmul : A.b i*s=|frobenius (uniformM A) G₀|+1 := by
      dsimp [s]; field_simp [ne_of_lt hbi]
    have hh := hNo G₀ hG₀ hStrict r hr
    rw [he,hmul] at hh
    linarith [le_abs_self (frobenius (uniformM A) G₀),abs_nonneg (frobenius (uniformM A) G₀)]
  have hs (e : Edges (prependGround A)) : (anchoredQ A ρ e)ᵀ=anchoredQ A ρ e := by
    ext i j
    exact congrFun (congrFun (q_symm (prependGround A) ρ e) i.succ) j.succ
  have hNonneg : ∀ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef →
      (∀ e, 0 ≤ frobenius (anchoredQ A ρ e) G) → 0 ≤ frobenius (uniformM A) G := by
    intro G hG hq
    by_contra! hneg
    have hlin : Continuous (fun δ : ℝ => frobenius (uniformM A) G +
      δ*frobenius (uniformM A) G₀) := by fun_prop
    have h0 : frobenius (uniformM A) G + 0*frobenius (uniformM A) G₀ < 0 := by simpa
    have ht : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 :=
      mem_nhdsWithin_of_mem_nhds (hlin.continuousAt.eventually (Iio_mem_nhds h0))
    have hb' : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<δ ∧
      frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 := by
      filter_upwards [self_mem_nhdsWithin,ht] with δ hd ht; exact ⟨hd,ht⟩
    obtain ⟨δ,hδ,hneg'⟩ := hb'.exists
    let G' := G + δ • G₀
    have hfrob (M : Matrix (Fin n) (Fin n) ℝ) :
        frobenius M G' = frobenius M G + δ*frobenius M G₀ := by
      unfold RKCertificateDual.frobenius G'
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hG' : G'.PosSemidef := hG.add (hG₀.smul hδ.le)
    have hStr (e) : 0 < frobenius (anchoredQ A ρ e) G' := by
      rw [hfrob]
      exact add_pos_of_nonneg_of_pos (hq e) (mul_pos hδ (hStrict e))
    have hcontr := hNo G' hG' hStr (fun _ => 0) (fun _ => le_rfl)
    simp [hfrob] at hcontr
    linarith
  obtain ⟨γ,hγ,hS⟩ :=
    certificate_from_nonnegative_gram_generic _ (uniformM_symm A) _ hs G₀ hG₀ hStrict hNonneg
  have hopt : orderFiveZeroStartPlane (prependGround A) := by
    intro f u t hf hz hu
    obtain ⟨C,ε,hC,hε,h⟩ := ho f u t hf hz hu
    exact ⟨C,ε,hC,hε,fun s hs hs' => by simpa only [prependGround_step] using h s hs hs'⟩
  have hbp : ∀ i, 0 ≤ (prependGround A).b i := by
    intro i
    induction i using Fin.cases <;> simp [prependGround,hb]
  have hsentinel (i : Fin (n+1)) (hi : some (0 : Fin (n+1)) = some i) :
      (prependGround A).c i = 0 ∧ (prependGround A).b i = 0 := by
    simpa [← Option.some.inj hi,prependGround]
  apply no_order_five_psd_certificate_with_sentinel (prependGround A) hopt ρ hρ hbp γ hγ
    (some 0) hsentinel
  rw [ground_mask_lift]
  exact grounded_matrix_lift_posSemidef _ hS

end
end RKUniform
