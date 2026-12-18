import MZConcreteOperator
open scoped BigOperators RealInnerProductSpace
namespace MZCompletion
set_option synthInstance.maxHeartbeats 100000
noncomputable section

def p6kernel {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun a b => p6conditional word p π A (fun z => if z=b then 1 else 0) a

theorem p6kernel_mulVec {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hπ : ∀ a,0<π a) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (g : Fin (d+1) → ℝ) :
    (p6kernel word p π A).mulVec g = p6conditional word p π A g := by
  let B := p6rawLin word p π A
  have hb (f : Fin (d+1) → ℝ) (a : Fin (d+1)) :
      (B (p6encode π f)) a = Real.sqrt (π a) * p6conditional word p π A f a := by
    change _ = _
    simp only [B, p6rawLin, LinearMap.coe_mk, AddHom.coe_mk, p6_decode_encode π hπ]
    rfl
  let e (b : Fin (d+1)) : Fin (d+1) → ℝ := fun a => if a=b then 1 else 0
  have coord (a : Fin (d+1)) (F : Fin (d+1) → p6Space d) :
      (∑ b,F b) a = ∑ b,(F b) a := by
    let ev : p6Space d →ₗ[ℝ] ℝ :=
      (LinearMap.proj a : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap
    exact map_sum ev F Finset.univ
  have he : p6encode π g = ∑ b, g b • p6encode π (e b) := by
    apply WithLp.ofLp_injective
    funext a
    change (p6encode π g) a = (∑ b, g b • p6encode π (e b)) a
    rw [coord]
    simp [p6encode,e,PiLp.smul_apply,mul_comm]
  funext a
  have hx := congrArg (fun z : p6Space d => z a) (congrArg B he)
  simp only [map_sum,map_smul,coord,PiLp.smul_apply,smul_eq_mul,hb] at hx
  rw [Matrix.mulVec, dotProduct]
  simp only [p6kernel]
  have hv : Real.sqrt (π a) * (∑ b, p6conditional word p π A (e b) a * g b) =
      Real.sqrt (π a) * p6conditional word p π A g a := by
    rw [Finset.mul_sum, hx]
    apply Finset.sum_congr rfl
    intro b _
    ring
  exact (mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hπ a))) hv)

theorem p6conditional_one {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hπ : ∀ a,0<π a) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (hA : ∀ s, ∑ j,A s j = 1)
    (hm : ∀ f : Fin (d+1) → ℝ, expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a)
    (a : Fin (d+1)) :
    p6conditional word p π A 1 a = 1 := by
  have ha := hm (fun b => if b=a then 1 else 0)
  simp only [expectation,mul_ite,mul_one,mul_zero] at ha
  have hac : (∑ s : Hidden W (n+1), if word s.1 s.2=a then phi (n+1) p s else 0) = π a := by
    simpa using ha
  unfold p6conditional
  simp only [Pi.one_apply, Matrix.mulVec, dotProduct, mul_one, hA, hac]
  exact div_self (hπ a).ne'
theorem p6_worst_row_tv {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hπ : ∀ a,0<π a) (hπsum : ∑ a,π a=1)
    (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (hA : ∀ s, ∑ j,A s j = 1)
    (hs : ∀ F, expectation (n+1) p (A.mulVec F) = expectation (n+1) p F)
    (hm : ∀ f : Fin (d+1) → ℝ, expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a)
    (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (hP : ∀ i, ∑ j,P i j = 1)
    (C : p6Center π →L[ℝ] p6Center π)
    (hC : ∀ x, (C x : p6Space d) = p6encode π (P.mulVec (p6decode π x)))
    (a : Fin (d+1)) :
    (∑ b, |p6kernel word p π A a b-P a b|)/2 ≤
      ‖p6observed word p π hπ A hs hm-C‖ / (2*Real.sqrt (π a)) := by
  let K := p6kernel word p π A
  let O := p6observed word p π hπ A hs hm
  let s (b : Fin (d+1)) : ℝ := if 0 ≤ K a b-P a b then 1 else -1
  let m := ∑ b, π b * s b
  let g (b : Fin (d+1)) := s b-m
  have hgs : Centered π g := by
    simp [Centered,g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hπsum,m]
  let x : p6Center π := ⟨p6encode π g,(p6_encode_center π _ (fun b => (hπ b).le)).2 hgs⟩
  have hsq (b : Fin (d+1)) : s b*s b = 1 := by unfold s; split <;> norm_num
  have hx : ‖x‖ ≤ 1 := by
    have hz : ‖x‖^2 = 1-m^2 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (p6encode π g) (p6encode π g) = _
      rw [p6_inner_encode π _ _ (fun b => (hπ b).le)]
      simp_rw [show ∀ b, π b*(g b*g b) = π b-2*m*(π b*s b)+π b*m^2 from
        fun b => by unfold g; nlinarith only [congrArg (fun u : ℝ => π b*u) (hsq b)]]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hπsum]
      change 1-2*m*m+1*m^2 = _
      ring
    nlinarith [norm_nonneg x, sq_nonneg m]
  have hK : ∑ b,K a b = 1 := by
    have z := congrFun (p6kernel_mulVec word p π hπ A 1) a
    simpa [K,Matrix.mulVec,dotProduct, p6conditional_one word p π hπ A hA hm] using z
  have ht : ∑ b, (K a b-P a b)*g b = ∑ b, |K a b-P a b| := by
    simp_rw [g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    rw [Finset.sum_sub_distrib,hK,hP,sub_self,zero_mul,sub_zero]
    apply Finset.sum_congr rfl
    intro b _
    unfold s
    split
    · simp_all [abs_of_nonneg]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      ring
  have hval : ((O-C) x : p6Space d) a = Real.sqrt (π a) * (∑ b, |K a b-P a b|) := by
    have hO : (O x : p6Space d) = p6encode π (p6conditional word p π A g) := by
      change p6encode π (p6conditional word p π A (p6decode π (p6encode π g))) = _
      rw [p6_decode_encode π hπ]
    have hC' : (C x : p6Space d) = p6encode π (P.mulVec g) := by
      rw [hC]
      change p6encode π (P.mulVec (p6decode π (p6encode π g))) = _
      rw [p6_decode_encode π hπ]
    change (O x : p6Space d) a-(C x : p6Space d) a = _
    rw [hO,hC',← p6kernel_mulVec word p π hπ A]
    change Real.sqrt (π a)*(K.mulVec g a) - Real.sqrt (π a)*(P.mulVec g a) = _
    rw [← mul_sub, ← ht]
    simp only [Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
  have ha : 0 < Real.sqrt (π a) := Real.sqrt_pos.2 (hπ a)
  have hpoint := PiLp.norm_apply_le (((O-C) x : p6Center π) : p6Space d) a
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))] at hpoint
  have hb := hpoint.trans ((O-C).le_opNorm x)
  have hc := hb.trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  change (∑ b, |K a b-P a b|)/2 ≤ ‖O-C‖/(2*Real.sqrt (π a))
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hc]
/-- All-time worst-cell total variation for the actual conditional matrices
of the finite positive completion. The target operator is the exact centered
restriction of its row-stochastic conditional matrices, not an approximate
model. Here m is any positive lower bound on all stationary label weights. -/
theorem p6_concrete_alltime_tv {n d : ℕ}
    (q : Word n d → ℝ) (π : Fin (d+1) → ℝ) (m : ℝ)
    (hmpos : 0<m) (hmle : ∀ a,m≤π a)
    (P : ℝ → Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (C : ℝ → (p6Center π →L[ℝ] p6Center π))
    (hP : ∀ t ≥ 0, ∀ i, ∑ j,P t i j=1)
    (hPnonneg : ∀ t ≥ 0, ∀ i j, 0≤P t i j)
    (hC : ∀ t ≥ 0, ∀ x, (C t x : p6Space d) = p6encode π ((P t).mulVec (p6decode π x)))
    (M L γ h t₀ : ℝ) (hn : 1≤n) (hh : 0<h)
    (hq : ∀ w,0≤q w) (hqsum : ∑ w,q w=1)
    (hπ : ∑ a,π a=1) (hm : ∀ i a, massAt id q i a=π a)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hg : 0 < γ) (ht₀ : 0 < t₀)
    (decay : ∀ t ≥ 0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (lip : ∀ a ≥ 0, ∀ b ≥ 0, ‖C a-C b‖ ≤ L*|a-b|)
    (lag : ∀ (f g : p6Center π) (k : ℕ), k < n+1 →
      finiteInputLag q π (p6decode π f) (p6decode π g) k =
        p6ConcreteProbe π f g (C (h*k))) :
    ∃ (W : Type) (hfint : Fintype W) (hdec : DecidableEq W)
        (word : W → Word n d) (p : W → ℝ),
      letI : Fintype W := hfint
      letI : DecidableEq W := hdec
      (∀ w, 0 < p w) ∧ (∑ w,p w=1) ∧
      Fintype.card (Hidden W (n+1)) ≤ (n+1)*(1+(n+1)*d+n*d^2) ∧
      ∀ t ≥ 0, ∀ a,
        let K := p6kernel word p π (transition (tick (n+1) p) h t)
        let δ := (1-Real.exp (-γ*h))/h
        (∀ b, 0≤K a b) ∧ (∑ b,K a b=1) ∧
        (∑ b, |K a b-P t a b|)/2 ≤
         (M/(Real.exp 1*γ*(h*(n+1:ℝ))) +
          max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀))) / (2*Real.sqrt m) := by
  have hπpos (a) : 0<π a := hmpos.trans_le (hmle a)
  obtain ⟨W,hf,hd,word,p,hp,hpsum,hcard,hMarg,hStat,H⟩ :=
    p6_concrete_alltime q π hπpos C M L γ h t₀ hn hh hq hqsum hπ hm hM hL hg ht₀ decay lip lag
  letI := hf
  letI := hd
  refine ⟨W,hf,hd,word,p,hp,hpsum,hcard,fun t ht a => ?_⟩
  let A := transition (tick (n+1) p) h t
  let K := p6kernel word p π A
  have hA := ctmc_row_sum (n+1) p hpsum h t
  have hRow : ∑ b,K a b=1 := by
    have z := congrFun (p6kernel_mulVec word p π hπpos A 1) a
    simpa [K,Matrix.mulVec,dotProduct, p6conditional_one word p π hπpos A hA hMarg] using z
  have hKn (b) : 0 ≤ K a b := by
    unfold K p6kernel p6conditional
    apply div_nonneg _ (hπpos a).le
    apply Finset.sum_nonneg
    intro s _
    split
    · unfold phi
      apply mul_nonneg (div_nonneg (hp _).le (by positivity))
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_nonneg (fun j _ => mul_nonneg
        (ctmc_nonnegative (n+1) p (fun w => (hp w).le) hh ht s j)
        (by dsimp; split <;> norm_num))
    · exact le_rfl
  refine ⟨hKn,hRow,?_⟩
  have hTV := p6_worst_row_tv word p π hπpos hπ A hA (hStat t) hMarg
    (P t) (hP t ht) (C t) (hC t ht) a
  have hh' := (H t ht).1
  have hsmall : 0 < 2*Real.sqrt m := by positivity
  have hsqrt : 2*Real.sqrt m ≤ 2*Real.sqrt (π a) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmle a)) (by norm_num)
  have hnon := (norm_nonneg (p6observed word p π hπpos A (hStat t) hMarg - C t)).trans hh'
  exact hTV.trans ((div_le_div_of_nonneg_right hh' (by positivity)).trans
    (div_le_div_of_nonneg_left hnon hsmall hsqrt))
end
end MZCompletion
#print axioms MZCompletion.p6_concrete_alltime_tv
