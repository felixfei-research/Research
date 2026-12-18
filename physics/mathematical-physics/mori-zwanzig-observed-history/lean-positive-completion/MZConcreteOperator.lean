import MZQuantitative
open scoped BigOperators RealInnerProductSpace
namespace MZCompletion
noncomputable section
abbrev p6Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
def p6encode {d : ℕ} (π f : Fin (d+1) → ℝ) : p6Space d :=
  WithLp.toLp 2 (fun a => Real.sqrt (π a)*f a)
def p6decode {d : ℕ} (π : Fin (d+1) → ℝ) (x : p6Space d) : Fin (d+1) → ℝ :=
  fun a => x a / Real.sqrt (π a)
theorem p6_encode_decode {d : ℕ} (π : Fin (d+1) → ℝ) (hπ : ∀ a,0<π a)
    (x : p6Space d) : p6encode π (p6decode π x) = x := by
  apply WithLp.ofLp_injective
  funext a
  change Real.sqrt (π a) * (x a / Real.sqrt (π a)) = x a
  field_simp [ne_of_gt (Real.sqrt_pos.2 (hπ a))]
theorem p6_decode_encode {d : ℕ} (π : Fin (d+1) → ℝ) (hπ : ∀ a,0<π a)
    (f : Fin (d+1) → ℝ) : p6decode π (p6encode π f) = f := by
  funext a
  change Real.sqrt (π a) * f a / Real.sqrt (π a) = f a
  field_simp [ne_of_gt (Real.sqrt_pos.2 (hπ a))]
def p6Center {d : ℕ} (π : Fin (d+1) → ℝ) : Submodule ℝ (p6Space d) :=
  LinearMap.ker (innerSL ℝ (p6encode π 1)).toLinearMap
theorem p6_inner_encode {d : ℕ} (π f g : Fin (d+1) → ℝ) (hπ : ∀ a,0≤π a) :
    inner ℝ (p6encode π f) (p6encode π g) = ∑ a, π a * (f a*g a) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  change (Real.sqrt (π a)*g a) * (Real.sqrt (π a)*f a) = _
  rw [show (Real.sqrt (π a)*g a) * (Real.sqrt (π a)*f a) =
    (Real.sqrt (π a))^2 * (f a*g a) by ring, Real.sq_sqrt (hπ a)]
theorem p6_encode_center {d : ℕ} (π f : Fin (d+1) → ℝ) (hπ : ∀ a,0≤π a) :
    p6encode π f ∈ p6Center π ↔ Centered π f := by
  change inner ℝ (p6encode π 1) (p6encode π f) = 0 ↔ _
  rw [p6_inner_encode π _ _ hπ]
  simp [Centered]
def p6conditional {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (g : Fin (d+1) → ℝ) (a : Fin (d+1)) : ℝ :=
  (∑ s, if word s.1 s.2 = a then
    phi (n+1) p s * (A.mulVec (fun z : Hidden W (n+1) => g (word z.1 z.2))) s else 0) / π a

theorem p6_conditional_corr {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hπ : ∀ a,0<π a) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (f g : Fin (d+1) → ℝ) :
    (∑ a, π a * (f a * p6conditional word p π A g a)) = readoutCorr word p A f g := by
  classical
  unfold p6conditional readoutCorr expectation
  simp_rw [show ∀ a (v : ℝ), π a * (f a * (v/π a)) = f a*v from fun a v => by
    field_simp [(hπ a).ne']]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [mul_ite, mul_zero]
  simp [Finset.sum_ite_eq', mul_left_comm]

theorem p6_conditional_center {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hπ : ∀ a,0<π a) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (hs : ∀ F, expectation (n+1) p (A.mulVec F) = expectation (n+1) p F)
    (hm : ∀ f : Fin (d+1) → ℝ, expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a)
    (g : Fin (d+1) → ℝ) (hg : Centered π g) :
    Centered π (p6conditional word p π A g) := by
  have h := p6_conditional_corr word p π hπ A 1 g
  simp only [Pi.one_apply, one_mul, readoutCorr] at h
  unfold Centered at *
  rw [h, hs, hm, hg]
def p6rawLin {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ) : p6Space d →ₗ[ℝ] p6Space d where
  toFun x := p6encode π (p6conditional word p π A (p6decode π x))
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext a
    change Real.sqrt (π a) * p6conditional word p π A (p6decode π (x+y)) a =
      Real.sqrt (π a) * p6conditional word p π A (p6decode π x) a +
      Real.sqrt (π a) * p6conditional word p π A (p6decode π y) a
    simp only [p6decode, p6conditional, PiLp.add_apply, add_div, Matrix.mulVec, dotProduct,
      mul_add, Finset.sum_add_distrib]
    rw [← mul_add, ← add_div, ← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro s _
    split <;> ring
  map_smul' c x := by
    apply WithLp.ofLp_injective
    funext a
    change Real.sqrt (π a) * p6conditional word p π A (p6decode π (c • x)) a =
      c * (Real.sqrt (π a) * p6conditional word p π A (p6decode π x) a)
    simp only [p6decode, p6conditional, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    simp_rw [mul_div_assoc]
    simp_rw [show ∀ u v : ℝ, u*(c*v)=c*(u*v) from fun u v => by ring,
      ← Finset.mul_sum]
    conv_rhs => rw [mul_left_comm c]
    congr 1
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    split <;> simp_all <;> ring

def p6observed {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hπ : ∀ a,0<π a) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (hs : ∀ F, expectation (n+1) p (A.mulVec F) = expectation (n+1) p F)
    (hm : ∀ f : Fin (d+1) → ℝ, expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a) :
    p6Center π →L[ℝ] p6Center π :=
  LinearMap.toContinuousLinearMap
    (((p6rawLin word p π A).comp (p6Center π).subtype).codRestrict (p6Center π) (fun x => by
      change p6encode π (p6conditional word p π A (p6decode π x)) ∈ p6Center π
      apply (p6_encode_center π _ (fun a => (hπ a).le)).2
      apply p6_conditional_center word p π hπ A hs hm
      apply (p6_encode_center π _ (fun a => (hπ a).le)).1
      simpa only [p6_encode_decode π hπ] using x.property))

def p6ConcreteProbe {d : ℕ} (π : Fin (d+1) → ℝ) (f g : p6Center π) :
    (p6Center π →L[ℝ] p6Center π) →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (ContinuousLinearMap.apply ℝ (p6Center π) g)

theorem p6_observed_corr {W : Type} [Fintype W] {n d : ℕ}
    (word : W → Word n d) (p : W → ℝ) (π : Fin (d+1) → ℝ)
    (hπ : ∀ a,0<π a) (A : Matrix (Hidden W (n+1)) (Hidden W (n+1)) ℝ)
    (hs : ∀ F, expectation (n+1) p (A.mulVec F) = expectation (n+1) p F)
    (hm : ∀ f : Fin (d+1) → ℝ, expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a)
    (f g : p6Center π) :
    p6ConcreteProbe π f g (p6observed word p π hπ A hs hm) =
      readoutCorr word p A (p6decode π f) (p6decode π g) := by
  change inner ℝ (f : p6Space d)
    (p6encode π (p6conditional word p π A (p6decode π g))) = _
  conv_lhs => rw [← p6_encode_decode π hπ f]
  rw [p6_inner_encode π _ _ (fun a => (hπ a).le), p6_conditional_corr word p π hπ]
/-- P.6 for the actual conditional operators, on the stationary centered
weighted Hilbert space transported isometrically by multiplication by √π. -/
theorem p6_concrete_alltime {n d : ℕ}
    (q : Word n d → ℝ) (π : Fin (d+1) → ℝ) (hπpos : ∀ a,0<π a)
    (C : ℝ → (p6Center π →L[ℝ] p6Center π))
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
      ∃ (hMarg : ∀ f : Fin (d+1) → ℝ,
          expectation (n+1) p (fun s => f (word s.1 s.2)) = ∑ a,π a*f a)
        (hStat : ∀ (t : ℝ) (F : Hidden W (n+1) → ℝ),
          expectation (n+1) p ((transition (tick (n+1) p) h t).mulVec F) =
            expectation (n+1) p F),
      ∀ (t : ℝ), 0 ≤ t →
        let O := p6observed word p π hπpos (transition (tick (n+1) p) h t) (hStat t) hMarg
        let δ := (1-Real.exp (-γ*h))/h
        ‖O-C t‖ ≤ M/(Real.exp 1*γ*(h*(n+1:ℝ))) +
          max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀)) ∧
        ‖O‖ ≤ M*Real.exp (-δ*t) := by
  obtain ⟨W,hf,hd,word,p,hp,hpsum,hcard,hMarg,_,_,_,_,_,_,_,_,hStat,hc⟩ :=
    finite_positive_completion q π h hn hh hq hqsum hπ hm
  letI := hf
  letI := hd
  refine ⟨W,hf,hd,word,p,hp,hpsum,hcard,hMarg,hStat,fun t ht => ?_⟩
  let O := p6observed word p π hπpos (transition (tick (n+1) p) h t) (hStat t) hMarg
  let R := p6_response C h (n+1) t
  have centered (f : p6Center π) : Centered π (p6decode π f) :=
    (p6_encode_center π _ (fun a => (hπpos a).le)).1
      (by simpa only [p6_encode_decode π hπpos] using f.property)
  have test (f g : p6Center π) : p6ConcreteProbe π f g O = p6ConcreteProbe π f g R := by
    change p6ConcreteProbe π f g O = p6ConcreteProbe π f g (p6_response C h (n+1) t)
    rw [p6_response_probe C h t M γ (n+1) hh ht hM decay]
    rw [show p6ConcreteProbe π f g O =
      readoutCorr word p (transition (tick (n+1) p) h t) (p6decode π f) (p6decode π g) from
        p6_observed_corr word p π hπpos _ (hStat t) hMarg f g]
    rw [← (hc _ _ (centered f) (centered g) t).tsum_eq]
    apply tsum_congr
    intro k
    by_cases hk : k<n+1
    · have hle : (k:ℝ) / ((n+1:ℕ):ℝ) ≤ 1 :=
        (div_le_one (by positivity)).2 (by exact_mod_cast hk.le)
      push_cast at hle
      simp [hk, p6_taper, min_eq_left hle, lag f g k hk]
    · have hle : 1 ≤ (k:ℝ) / ((n+1:ℕ):ℝ) :=
        (le_div_iff₀ (by positivity)).2 (by
          simpa using (show ((n+1:ℕ):ℝ) ≤ k by exact_mod_cast Nat.le_of_not_gt hk))
      push_cast at hle
      simp [hk, p6_taper, min_eq_right hle]
  have heq : O = R := by
    ext g : 1
    have hx := test (O g-R g) g
    change inner ℝ (O g-R g) (O g) = inner ℝ (O g-R g) (R g) at hx
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_right, hx, sub_self]
  change ‖O-C t‖ ≤ _ ∧ ‖O‖ ≤ _
  rw [heq]
  simpa only [Nat.cast_add, Nat.cast_one] using
    p6_uniform_bound C M L γ h t₀ (n+1) hM hL hg hh ht₀ (by omega) decay lip t ht
end
end MZCompletion
#print axioms MZCompletion.p6_concrete_alltime
