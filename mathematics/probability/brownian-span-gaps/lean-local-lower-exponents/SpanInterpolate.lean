import SpanLowerComponents
open Set Filter
open scoped Topology
namespace BrownianSpan

theorem localCount_mono {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) (pos : Bool)
    {a b ε δ : ℝ} (hε : 0<ε) (hδ : ε≤δ) :
    Nat.card (LocalLongComponents W pos δ a b) ≤ Nat.card (LocalLongComponents W pos ε a b) := by
  letI := finite_long_components_at_positive hW pos hε
  let T := LocalLongComponents W pos ε a b
  let D := LocalLongComponents W pos δ a b
  letI : Finite (HitComponents W pos ε a b) :=
    inferInstanceAs (Finite {C : LongComponents W pos ε // ∃ x∈C.1,(x:ℝ)∈Ioo a b})
  letI : Finite T := Finite.of_injective (fun C : T=>C.1) Subtype.val_injective
  let f : D→T := fun C => ⟨⟨⟨C.1.1.1,⟨C.1.1.2.1,hδ.trans_lt C.1.1.2.2⟩⟩,C.1.2⟩,C.2⟩
  have hi : Function.Injective f := by
    intro C D h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : T => p.1.1.1) h
  exact Nat.card_le_card_of_injective f hi

theorem inverse_count_geometric {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {a b C K k s : ℝ} (hC : 0<C) (hK : 0<K) (hk : 0<k) (hs : 0<s)
    (hcount : ∀ᶠ n : ℕ in atTop, ∀ pos,
      K*Real.exp (s*(n:ℝ)) ≤
        (Nat.card (LocalLongComponents W pos (C*Real.exp (-k*n)) a b):ℝ)+2) :
    ∃ d m : ℝ, 0<d ∧ 0<m ∧ ∀ ε∈Ioo 0 d,∀ pos,
      m*ε^(-s/k) ≤ (Nat.card (LocalLongComponents W pos ε a b):ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcount
  let u := s/k
  let M := K*Real.exp (-s)*C^u
  have hu : 0<u := div_pos hs hk
  have hM : 0<M := by dsimp [M]; positivity
  let d := min (C*Real.exp (-k*N)) ((M/4)^(1/u))
  have hd : 0<d := lt_min (mul_pos hC (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨d,M/2,hd,half_pos hM,?_⟩
  intro ε hε pos
  have hε0 : 0<ε := hε.1
  have hεC : ε<C*Real.exp (-k*N) := hε.2.trans_le (min_le_left _ _)
  let x := Real.log (C/ε)/k
  have hX : (N:ℝ)≤x := by
    have h1 : Real.exp (k*N)<C/ε := by
      rw [lt_div_iff₀ hε0]
      have h := mul_lt_mul_of_pos_left hεC (Real.exp_pos (k*N))
      rw [mul_left_comm,← Real.exp_add,show k*(N:ℝ)+(-k)*(N:ℝ)=0 by ring,Real.exp_zero,mul_one,mul_comm] at h
      simpa [mul_comm] using h
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    apply (le_div_iff₀ hk).2
    linarith only [h2]
  let n := ⌊x⌋₊
  have hx0 : 0≤x := (Nat.cast_nonneg N).trans hX
  have hn : N≤n := Nat.le_floor hX
  have hnx : (n:ℝ)≤x := Nat.floor_le hx0
  have hxN : x<(n:ℝ)+1 := Nat.lt_floor_add_one x
  have hsmall : ε≤C*Real.exp (-k*n) := by
    have h₁ : Real.exp (k*n)≤C/ε := by
      unfold x at hnx
      have h := (le_div_iff₀ hk).1 hnx
      rw [mul_comm] at h
      exact (Real.exp_le_exp.2 h).trans_eq (Real.exp_log (div_pos hC hε0))
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).2
    rw [mul_comm]
    exact (le_div_iff₀ hε0).1 h₁
  have h₂ : M*ε^(-s/k)≤K*Real.exp (s*(n:ℝ)) := by
    have hpre : u*Real.log (C/ε)-s≤s*(n:ℝ) := by
      have ht := mul_le_mul_of_nonneg_left hxN.le hs.le
      have he : u*Real.log (C/ε)=s*x := by unfold u x; ring
      rw [he]
      linarith only [ht]
    calc
      _ = K*Real.exp (u*Real.log (C/ε)-s) := by
        unfold M
        rw [Real.rpow_def_of_pos hC, Real.rpow_def_of_pos hε0,Real.log_div hC.ne' hε0.ne']
        simp only [mul_assoc,← Real.exp_add]
        congr 2
        unfold u
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpre) hK.le
  have hd' : ε≤(M/4)^(1/u) := hε.2.le.trans (min_le_right _ _)
  have h3 : ε^u≤M/4 := by
    refine (Real.rpow_le_rpow hε0.le hd' hu.le).trans_eq ?_
    rw [← Real.rpow_mul (by positivity : 0≤M/4),show 1/u*u=1 by field_simp [hu.ne'],Real.rpow_one]
  have h4 : 4≤M*ε^(-s/k) := by
    rw [show -s/k= -u by unfold u; ring,Real.rpow_neg hε0.le,← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hε0 _)]
    linarith only [h3]
  have hCount := h₂.trans (hN _ hn pos)
  have hM' := localCount_mono hW pos (a:=a) (b:=b) hε0 hsmall
  have hnat : (Nat.card (LocalLongComponents W pos (C*Real.exp (-k*n)) a b):ℝ)≤
      (Nat.card (LocalLongComponents W pos ε a b):ℝ) := by exact_mod_cast hM'
  nlinarith only [hCount,h4,hnat]

end BrownianSpan
