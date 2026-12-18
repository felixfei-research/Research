import MZConcreteOperator
namespace MZCompletion
set_option maxHeartbeats 1500000
noncomputable section

def p6time (M γ ε : ℝ) : ℝ := 1+(2/γ)*Real.log ((1+4*M)/ε)
def p6scale (L γ : ℝ) : ℝ := 1+γ+4*(1+L)^2
def p6step (M L γ ε : ℝ) : ℝ := ε^2/(p6scale L γ*p6time M γ ε)
def p6area (M γ : ℝ) : ℝ := 1+2*M/γ
def p6num (M L γ ε : ℝ) : ℕ :=
  max 2 ⌈p6area M γ/(ε*p6step M L γ ε)⌉₊
def p6cost (M L γ : ℝ) : ℝ :=
  3+p6area M γ*p6scale L γ*(1+(2/γ)*(Real.log (1+4*M)+1))

theorem p6_parameter_choice (M L γ ε : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hg : 0 < γ)
    (he : 0 < ε) (he1 : ε ≤ Real.exp (-1)) :
    let t₀ := p6time M γ ε
    let h := p6step M L γ ε
    let N := p6num M L γ ε
    let δ := (1-Real.exp (-γ*h))/h
    0<t₀ ∧ 0<h ∧ 2≤N ∧ 1≤p6cost M L γ ∧
    M/(Real.exp 1*γ*(h*N)) + max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀)) ≤ ε ∧
    (N:ℝ) ≤ p6cost M L γ * (Real.log (1/ε)/ε^3) := by
  dsimp only
  let D := 1+4*M
  let A := p6area M γ
  let B := p6scale L γ
  let t := p6time M γ ε
  let h := p6step M L γ ε
  let N := p6num M L γ ε
  let δ := (1-Real.exp (-γ*h))/h
  let l := Real.log (1/ε)
  let K := 1+(2/γ)*(Real.log D+1)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hA : 0<A := by dsimp [A,p6area]; positivity
  have hB : 0<B := by dsimp [B,p6scale]; positivity
  have hγB : γ≤B := by dsimp [B,p6scale]; nlinarith [sq_nonneg (1+L)]
  have hB2 : 4*(1+L)^2≤B := by dsimp [B,p6scale]; linarith
  have helog : Real.log ε ≤ -1 := by
    simpa [Real.log_exp] using Real.log_le_log he he1
  have hl : 1≤l := by dsimp [l]; rw [one_div,Real.log_inv]; linarith
  have he' : ε≤1 := he1.trans (by rw [← Real.exp_zero,Real.exp_le_exp]; norm_num)
  have hDlog : 0≤Real.log D := Real.log_nonneg hD
  have hDε : 0<D/ε := div_pos (by linarith) he
  have hlog : Real.log (D/ε) = Real.log D+l := by
    rw [Real.log_div (by linarith : D≠0) he.ne']
    dsimp [l]
    rw [one_div,Real.log_inv]
    ring
  have htdef : t=1+(2/γ)*(Real.log D+l) := by
    change 1+(2/γ)*Real.log (D/ε) = _
    rw [hlog]
  have ht1 : 1≤t := by rw [htdef]; exact le_add_of_nonneg_right (by positivity)
  have ht : 0<t := by linarith
  have hK : 0<K := by dsimp [K]; positivity
  have htK : t ≤ K*l := by
    rw [htdef]
    dsimp [K]
    have z := mul_nonneg hDlog (show 0≤l-1 by linarith)
    nlinarith [mul_nonneg (show 0≤2/γ by positivity) z]
  have hh : 0<h := by dsimp [h,p6step]; change 0<ε^2/(B*t); positivity
  have hdef : h*(B*t) = ε^2 := by
    change (ε^2/(B*t))*(B*t) = _
    field_simp
  have hγ : γ*h≤1 := by
    have hbt : B≤B*t := by nlinarith
    have hz : h*γ≤h*(B*t) := mul_le_mul_of_nonneg_left (hγB.trans hbt) hh.le
    rw [hdef] at hz
    nlinarith [mul_nonneg he.le (show 0≤1-ε by linarith)]
  have hδ : γ/2 ≤ δ := by
    let u := γ*h
    have hu : 0<u := mul_pos hg hh
    have hu1 : u≤1 := hγ
    have z := Real.add_one_le_exp u
    have w : Real.exp (-u) ≤ 1/(1+u) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hhalf : u/2 ≤ 1-1/(1+u) := by
      have hq : 1/(1+u) ≤ 1-u/2 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [mul_nonneg hu.le (show 0≤1-u by linarith)]
      linarith
    unfold δ
    rw [neg_mul]
    change γ/2 ≤ (1-Real.exp (-u))/h
    apply (le_div_iff₀ hh).2
    rw [show γ/2*h = u/2 by unfold u; ring]
    linarith
  have hN : 2≤N := le_max_left _ _
  have hQ : 0 ≤ A/(ε*h) := by positivity
  have hNlow : A/(ε*h) ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈A/(ε*h)⌉₊))
  have hNhi : (N:ℝ) ≤ A/(ε*h)+3 := by
    dsimp [N,p6num]
    rw [Nat.cast_max]
    exact max_le (by norm_num; linarith) (by
      have z := Nat.ceil_lt_add_one hQ
      change ↑⌈A/(ε*h)⌉₊ ≤ A/(ε*h)+3
      linarith)
  have hPosN : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have htaper : M/(Real.exp 1*γ*(h*(N:ℝ))) ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity)).2
    have ht := (div_le_iff₀ (mul_pos he hh)).mp hNlow
    have ha : 2*M ≤ γ*A := by
      dsimp [A,p6area]
      field_simp
      <;> nlinarith
    have hprod := mul_le_mul_of_nonneg_left ht hg.le
    have hee : 1 ≤ Real.exp 1 := by rw [← Real.exp_zero,Real.exp_le_exp]; norm_num
    have hlast : γ*(ε*h*(N:ℝ)) ≤ Real.exp 1*(γ*(ε*h*(N:ℝ))) :=
      le_mul_of_one_le_left (by positivity) hee
    nlinarith only [ha.trans hprod,hlast]
  have hlocal : L*Real.sqrt (h*t) ≤ ε/2 := by
    have ht' : h*t = ε^2/B := by
      apply (eq_div_iff hB.ne').2
      nlinarith only [hdef]
    have hb : Real.sqrt B ≥ 2*(1+L) := by
      have z := Real.sqrt_le_sqrt hB2
      rw [show 4*(1+L)^2 = (2*(1+L))^2 by ring,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at z
      exact z
    rw [ht',Real.sqrt_div (sq_nonneg ε),Real.sqrt_sq_eq_abs,abs_of_pos he,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg he.le (show 0≤Real.sqrt B-2*L by linarith only [hb])]
  have htail : 2*M*Real.exp (-δ*t) ≤ ε/2 := by
    have hearg : -δ*t ≤ -Real.log (D/ε) := by
      have z := mul_le_mul_of_nonneg_right hδ ht.le
      have ht' : γ/2*t = γ/2 + Real.log (D/ε) := by
        change γ/2*(1+(2/γ)*Real.log (D/ε)) = _
        field_simp
      linarith only [z,ht',hg]
    have heB := Real.exp_le_exp.mpr hearg
    rw [Real.exp_neg,Real.exp_log hDε, inv_div] at heB
    have z := mul_le_mul_of_nonneg_left heB (show 0≤2*M by positivity)
    have hz : 2*M*(ε/D) ≤ ε/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by linarith : 0<D)).2
      dsimp [D]
      nlinarith
    exact z.trans hz
  have hl3 : 1 ≤ l/ε^3 := by
    apply (le_div_iff₀ (pow_pos he 3)).2
    have x : ε^3 ≤ 1 := by
      exact pow_le_one₀ he.le he' 
    simpa using x.trans hl
  have hx : A/(ε*h) = A*B*t/ε^3 := by
    change A/(ε*(ε^2/(B*t)))=_
    field_simp
    <;> ring
  have hk : p6cost M L γ = 3+A*B*K := rfl
  have hc : 1≤p6cost M L γ := by
    rw [hk]; linarith [mul_nonneg (mul_nonneg hA.le hB.le) hK.le]
  refine ⟨ht,hh,hN,hc,?_,?_⟩
  · exact (add_le_add htaper (max_le hlocal htail)).trans_eq (by ring)
  · rw [hk]
    calc
      _ ≤ A/(ε*h)+3 := hNhi
      _ = (A*B)*(t/ε^3)+3 := by rw [hx]; ring
      _ ≤ (A*B)*(K*(l/ε^3))+3 := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA.le hB.le)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right htK (by positivity)
      _ ≤ (3+A*B*K)*(l/ε^3) := by nlinarith only [mul_le_mul_of_nonneg_left hl3 (by norm_num : (0:ℝ)≤3)]
/-- Construct an actual finite positive hidden realization whose operator
error is at most ε for every nonnegative time. The word lift hypothesis
is the precise input from any stationary finite observation process:
the sampled word marginals and tested lag coefficients coincide. -/
theorem p6_epsilon_state_count {d : ℕ}
    (π : Fin (d+1) → ℝ) (hπpos : ∀ a,0<π a) (hπ : ∑ a,π a=1)
    (C : ℝ → (p6Center π →L[ℝ] p6Center π))
    (M L γ ε : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hg : 0 < γ)
    (he : 0 < ε) (he1 : ε ≤ Real.exp (-1))
    (decay : ∀ t ≥ 0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (lip : ∀ a ≥ 0, ∀ b ≥ 0, ‖C a-C b‖ ≤ L*|a-b|)
    (wordLift : ∀ (n : ℕ), 1≤n → ∀ h : ℝ, 0<h →
      ∃ q : Word n d → ℝ, (∀ w,0≤q w) ∧ (∑ w,q w=1) ∧
        (∀ i a, massAt id q i a=π a) ∧
        ∀ (f g : p6Center π) (k : ℕ), k < n+1 →
          finiteInputLag q π (p6decode π f) (p6decode π g) k =
            p6ConcreteProbe π f g (C (h*k))) :
    let h := p6step M L γ ε
    let n := p6num M L γ ε - 1
    ∃ (W : Type) (hfint : Fintype W) (hdec : DecidableEq W)
        (word : W → Word n d) (p : W → ℝ),
      letI : Fintype W := hfint
      letI : DecidableEq W := hdec
      (∀ w, 0 < p w) ∧ (∑ w,p w=1) ∧
      (Fintype.card (Hidden W (n+1)):ℝ) ≤
        3*(p6cost M L γ)^2*(d+1:ℝ)^2*Real.log (1/ε)^2/ε^6 ∧
      ∃ (hMarg : ∀ f : Fin (d+1) → ℝ,
          expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a)
        (hStat : ∀ (t : ℝ) (F : Hidden W (n+1) → ℝ),
          expectation (n+1) p ((transition (tick (n+1) p) h t).mulVec F) =
            expectation (n+1) p F),
      (∀ (t : ℝ) (i j : Hidden W (n+1)), 0<t → 0<transition (tick (n+1) p) h t i j) ∧
      ∀ (t : ℝ), 0 ≤ t →
        ‖p6observed word p π hπpos (transition (tick (n+1) p) h t) (hStat t) hMarg - C t‖ ≤ ε := by
  dsimp only
  let N := p6num M L γ ε
  let n := N-1
  let h := p6step M L γ ε
  let t₀ := p6time M γ ε
  obtain ⟨ht₀,hh,hN,hK,heps,hsize⟩ := p6_parameter_choice M L γ ε hM hL hg he he1
  have hn : 1≤n := by dsimp [n,N]; omega
  have hnN : n+1=N := by dsimp [n,N]; omega
  obtain ⟨q,hq,hqs,hm,lag⟩ := wordLift n hn h hh
  obtain ⟨W,hf,hd,word,p,hp,hps,hcard,hMarg,hStat,H⟩ :=
    p6_concrete_alltime q π hπpos C M L γ h t₀ hn hh hq hqs hπ hm hM hL hg ht₀ decay lip lag
  letI := hf
  letI := hd
  refine ⟨W,hf,hd,word,p,hp,hps,?_,hMarg,hStat,?_,?_⟩
  · have hd : (d:ℝ)≤(d+1:ℝ) := by linarith
    have hd2 : (d:ℝ)^2≤(d+1:ℝ)^2 := by nlinarith
    have hn1 : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
    have hge : (0:ℝ)≤d := by positivity
    have hc : (Fintype.card (Hidden W (n+1)):ℝ) ≤
        ((n:ℝ)+1)*(1+((n:ℝ)+1)*d+(n:ℝ)*d^2) := by exact_mod_cast hcard
    have hbound : (Fintype.card (Hidden W (n+1)):ℝ) ≤ 3*(d+1:ℝ)^2*(N:ℝ)^2 := by
      have hz : (1:ℝ)+((n:ℝ)+1)*d+(n:ℝ)*d^2 ≤ 3*((n:ℝ)+1)*(d+1:ℝ)^2 := by
        have z₁ : (1:ℝ) ≤ ((n:ℝ)+1)*(d+1:ℝ)^2 := by
          have hdf : (1:ℝ) ≤ (d+1:ℝ)^2 := by nlinarith [show (0:ℝ)≤d by positivity]
          simpa only [mul_one] using (mul_le_mul hn1 hdf zero_le_one (by positivity))
        have z₂ := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ (d+1:ℝ)^2 by nlinarith) (show 0≤(n:ℝ)+1 by positivity)
        have z₃ := mul_le_mul (show (n:ℝ)≤(n:ℝ)+1 by linarith) hd2 (sq_nonneg _) (show 0≤(n:ℝ)+1 by positivity)
        nlinarith only [z₁,z₂,z₃]
      have w := hc.trans (mul_le_mul_of_nonneg_left hz (by positivity))
      have hcast : (n:ℝ)+1 = N := by exact_mod_cast hnN
      rw [hcast] at w
      convert w using 1 <;> ring
    have hn0 : (0:ℝ)≤N := by positivity
    have hs : (N:ℝ)^2 ≤ (p6cost M L γ*(Real.log (1/ε)/ε^3))^2 :=
      pow_le_pow_left₀ hn0 hsize 2
    refine hbound.trans ?_
    have z := mul_le_mul_of_nonneg_left hs (show 0≤3*(d+1:ℝ)^2 by positivity)
    convert z using 1 <;> field_simp <;> ring
  · intro t i j ht
    exact ctmc_strict (n+1) p hp hh ht i j
  · intro t ht
    apply (H t ht).1.trans
    have hcast : (n:ℝ)+1 = N := by exact_mod_cast hnN
    rw [hcast]
    exact heps
end
end MZCompletion
#print axioms MZCompletion.p6_epsilon_state_count
