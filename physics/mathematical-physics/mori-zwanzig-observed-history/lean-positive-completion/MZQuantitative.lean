import MZTheoremSix

namespace MZCompletion
theorem p6_weight_succ (r : ℝ) (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * poissonWeight r (k+1) = r * poissonWeight r k := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem p6_first (r : ℝ) : HasSum (fun k : ℕ => (k : ℝ) * poissonWeight r k) r := by
  have h := (poisson_mass r).mul_left r
  simp only [mul_one] at h
  have h' : HasSum (fun k : ℕ => ((k+1 : ℕ) : ℝ) * poissonWeight r (k+1)) r := by
    convert h using 1
    funext k
    exact p6_weight_succ r k
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => (k : ℝ) * poissonWeight r k) 1).mp h'

theorem p6_second (r : ℝ) : HasSum (fun k : ℕ => (k : ℝ)^2 * poissonWeight r k) (r^2+r) := by
  have h := ((p6_first r).add (poisson_mass r)).mul_left r
  have h' : HasSum (fun k : ℕ => ((k+1 : ℕ) : ℝ)^2 * poissonWeight r (k+1)) (r^2+r) := by
    convert h using 1
    · funext k
      rw [pow_two, mul_assoc, p6_weight_succ]
      push_cast
      ring
    · ring
  simpa using (hasSum_nat_add_iff (f := fun k : ℕ => (k : ℝ)^2 * poissonWeight r k) 1).mp h'
theorem p6_exp_weight (r z : ℝ) :
    HasSum (fun k : ℕ => poissonWeight r k * Real.exp ((k : ℝ)*z))
      (Real.exp (r*(Real.exp z-1))) := by
  have h := (poisson_mass (r*Real.exp z)).mul_left (Real.exp (r*(Real.exp z-1)))
  rw [mul_one] at h
  convert h using 1
  funext k
  simp only [poissonWeight, Real.exp_nat_mul, mul_pow]
  have hE : Real.exp (r*(Real.exp z-1)) * Real.exp (-(r*Real.exp z)) = Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (r*(Real.exp z-1)) * Real.exp (-(r*Real.exp z))) *
         (r^k * (Real.exp z)^k) / k.factorial := by rw [hE]; ring
    _ = _ := by ring

theorem p6_centered_second (r : ℝ) :
    HasSum (fun k : ℕ => ((k : ℝ)-r)^2 * poissonWeight r k) r := by
  have h := ((p6_second r).sub ((p6_first r).mul_left (2*r))).add
    ((poisson_mass r).mul_left (r^2))
  convert h using 1
  · funext k
    ring
  · ring
theorem p6_pointwise_taper (M γ T x : ℝ) (hM : 0 ≤ M) (hg : 0 < γ)
    (hT : 0 < T) :
    min (x / T) 1 * (M * Real.exp (-γ*x)) ≤ M / (Real.exp 1 * γ * T) := by
  have he := Real.add_one_le_exp (γ*x-1)
  have haux : γ*x ≤ Real.exp (γ*x-1) := by linarith
  have ht := mul_le_mul_of_nonneg_right haux (Real.exp_nonneg (-γ*x))
  rw [← Real.exp_add, show γ*x-1 + -γ*x = -1 by ring] at ht
  have hb : x * Real.exp (-γ*x) ≤ Real.exp (-1) / γ := by
    apply (le_div_iff₀ hg).2
    nlinarith only [ht]
  calc
    _ ≤ (x/T) * (M*Real.exp (-γ*x)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg hM (Real.exp_nonneg _))
    _ = (M/T)*(x*Real.exp (-γ*x)) := by ring
    _ ≤ (M/T)*(Real.exp (-1)/γ) :=
      mul_le_mul_of_nonneg_left hb (div_nonneg hM hT.le)
    _ = _ := by rw [Real.exp_neg]; ring
section Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem p6_average_norm {r : ℝ} (hr : 0 ≤ r) (f : ℕ → E)
    {b : ℕ → ℝ} {B : ℝ} (hb : HasSum (fun k => poissonWeight r k*b k) B)
    (hf : ∀ k, ‖f k‖ ≤ b k) :
    ‖∑' k, poissonWeight r k • f k‖ ≤ B := by
  have hw (k : ℕ) : 0 ≤ poissonWeight r k := by
    unfold poissonWeight
    positivity
  have hf' (k : ℕ) : ‖poissonWeight r k • f k‖ ≤ poissonWeight r k * b k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw k)]
    exact mul_le_mul_of_nonneg_left (hf k) (hw k)
  have hs := Summable.of_norm_bounded hb.summable hf'
  have hn := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hf' hb.summable
  exact (norm_tsum_le_tsum_norm hn).trans (hb.tsum_eq ▸ hn.tsum_le_tsum hf' hb.summable)

theorem p6_weighted_variance (h t : ℝ) (hh : 0 < h) :
    HasSum (fun k : ℕ => poissonWeight (t/h) k * (h*k-t)^2) (h*t) := by
  have z := (p6_centered_second (t/h)).mul_left (h^2)
  convert z using 1
  · funext k
    field_simp
    <;> ring
  · field_simp

theorem p6_expected_abs_bound (h t : ℝ) (hh : 0 < h) (ht : 0 < t) :
    ∃ b : ℕ → ℝ, (∀ k : ℕ, |h*k-t| ≤ b k) ∧
      HasSum (fun k => poissonWeight (t/h) k * b k) (Real.sqrt (h*t)) := by
  let s := Real.sqrt (h*t)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hh ht)
  have hsq : s^2 = h*t := Real.sq_sqrt (mul_nonneg hh.le ht.le)
  refine ⟨fun k => ((h*k-t)^2+s^2)/(2*s), fun k => ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (|h*(k : ℝ)-t|-s), sq_abs (h*(k : ℝ)-t)]
  · have x := ((p6_weighted_variance h t hh).add
      ((poisson_mass (t/h)).mul_left (s^2))).mul_left (1/(2*s))
    convert x using 1
    · funext k
      ring
    · change s = _
      rw [← hsq]
      field_simp
      <;> ring
noncomputable def p6_taper (N k : ℕ) : ℝ := 1 - min ((k : ℝ)/N) 1

theorem p6_alltime
    (C : ℝ → E) (M L γ h t₀ : ℝ) (N : ℕ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hg : 0 < γ) (hh : 0 < h)
    (ht₀ : 0 < t₀) (hN : 0 < N)
    (decay : ∀ t ≥ 0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (lip : ∀ a ≥ 0, ∀ b ≥ 0, ‖C a-C b‖ ≤ L*|a-b|)
    (t : ℝ) (ht : 0 < t) :
    let δ := (1-Real.exp (-γ*h))/h
    let D := ∑' k : ℕ, poissonWeight (t/h) k • (p6_taper N k • C (h*k))
    ‖D-C t‖ ≤ M/(Real.exp 1*γ*(h*N)) +
      max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀)) ∧
      ‖D‖ ≤ M*Real.exp (-δ*t) := by
  dsimp only
  let r := t/h
  let δ := (1-Real.exp (-γ*h))/h
  let T := h*(N:ℝ)
  let w := poissonWeight r
  let a := p6_taper N
  have hT : 0 < T := mul_pos hh (Nat.cast_pos.mpr hN)
  have hr : 0 ≤ r := div_nonneg ht.le hh.le
  have hhk (k : ℕ) : 0 ≤ h*(k:ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
  have ham (k : ℕ) : 0 ≤ a k := sub_nonneg.mpr (min_le_right _ _)
  have ha1 (k : ℕ) : a k ≤ 1 := sub_le_self _ (le_min (by positivity) zero_le_one)
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (by
    rw [← Real.exp_zero, Real.exp_le_exp]
    nlinarith [mul_pos hg hh])) hh.le
  have hdg : δ ≤ γ := by
    apply (div_le_iff₀ hh).2
    linarith [Real.add_one_le_exp (-γ*h)]
  have hm : HasSum (fun k : ℕ => w k * (M*Real.exp (-γ*(h*k))))
      (M*Real.exp (-δ*t)) := by
    convert (p6_exp_weight r (-γ*h)).mul_left M using 1
    · funext k
      rw [show -γ*(h*(k:ℝ)) = k*(-γ*h) by ring]
      ring
    · congr 2
      dsimp [δ,r]
      ring
  have hww (k : ℕ) : 0 ≤ w k := by unfold w poissonWeight; positivity
  have hnormF (k : ℕ) : ‖w k • C (h*k)‖ ≤ w k * (M*Real.exp (-γ*(h*k))) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hww k)]
    exact mul_le_mul_of_nonneg_left (decay _ (hhk k)) (hww k)
  have hnormD (k : ℕ) : ‖a k • C (h*k)‖ ≤ M*Real.exp (-γ*(h*k)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ham k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 k)).trans (decay _ (hhk k))
  have su : Summable (fun k : ℕ => w k • C (h*k)) :=
    Summable.of_norm_bounded hm.summable hnormF
  have sd : Summable (fun k : ℕ => w k • (a k • C (h*k))) :=
    Summable.of_norm_bounded hm.summable (fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hww k)]
      exact mul_le_mul_of_nonneg_left (hnormD k) (hww k))
  have env : ‖∑' k : ℕ, w k • (a k • C (h*k))‖ ≤ M*Real.exp (-δ*t) :=
    p6_average_norm hr _ hm hnormD
  refine ⟨?_,env⟩
  let U : E := ∑' k : ℕ, w k • C (h*k)
  have huC : ‖U‖ ≤ M*Real.exp (-δ*t) := p6_average_norm hr _ hm (fun k => decay _ (hhk k))
  simp only [w] at su sd
  have hdiff : ‖(∑' k : ℕ, w k • (a k • C (h*k)))-U‖ ≤ M/(Real.exp 1*γ*T) := by
    have h := p6_average_norm hr (fun k => (a k-1) • C (h*k))
      ((poisson_mass r).mul_right (M/(Real.exp 1*γ*T))) (fun k => by
        have ha : a k-1 = -(min ((k:ℝ)/N) 1) := by unfold a p6_taper; ring
        rw [norm_smul, Real.norm_eq_abs, ha, abs_neg, abs_of_nonneg (le_min (by positivity) zero_le_one)]
        calc
          _ ≤ min ((k:ℝ)/N) 1 * (M*Real.exp (-γ*(h*k))) :=
            mul_le_mul_of_nonneg_left (decay _ (hhk k)) (le_min (by positivity) zero_le_one)
          _ ≤ _ := by
            have he : h*(k:ℝ)/T = k/N := by dsimp [T]; field_simp
            rw [← he]
            exact p6_pointwise_taper M γ T (h*k) hM hg hT)
    rw [one_mul] at h
    simpa only [sub_smul, one_smul, smul_sub, sd.tsum_sub su] using h
  have hu : ‖U-C t‖ ≤ max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀)) := by
    by_cases he : t ≤ t₀
    · obtain ⟨b,hb,hs⟩ := p6_expected_abs_bound h t hh ht
      have h := p6_average_norm hr (fun k : ℕ => C (h*k)-C t)
        (b := fun k => L*b k) (B := L*Real.sqrt (h*t))
        (by convert hs.mul_left L using 1; funext k; ring)
        (fun k => (lip _ (hhk k) _ ht.le).trans (mul_le_mul_of_nonneg_left (hb k) hL))
      simp only [smul_sub, su.tsum_sub ((poisson_mass r).smul_const (C t)).summable,
        ((poisson_mass r).smul_const (C t)).tsum_eq, one_smul] at h
      exact h.trans ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hh.le)) hL).trans (le_max_left _ _))
    · have hex : Real.exp (-δ*t) ≤ Real.exp (-δ*t₀) := Real.exp_le_exp.mpr (by nlinarith)
      have hex' : Real.exp (-γ*t) ≤ Real.exp (-δ*t₀) :=
        (Real.exp_le_exp.mpr (by nlinarith)).trans hex
      exact (norm_sub_le _ _).trans ((add_le_add (huC.trans (mul_le_mul_of_nonneg_left hex hM))
        ((decay _ ht.le).trans (mul_le_mul_of_nonneg_left hex' hM))).trans
        (by convert le_max_right (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀)) using 1 <;> ring))
  exact (norm_sub_le_norm_sub_add_norm_sub _ U _).trans (add_le_add hdiff hu)
noncomputable def p6_response (C : ℝ → E) (h : ℝ) (N : ℕ) (t : ℝ) : E :=
  ∑' k : ℕ, poissonWeight (t/h) k • (p6_taper N k • C (h*k))

theorem p6_response_zero (C : ℝ → E) (h : ℝ) (N : ℕ) :
    p6_response C h N 0 = C 0 := by
  unfold p6_response
  rw [tsum_eq_single 0]
  · simp [poissonWeight,p6_taper]
  · intro k hk
    simp [poissonWeight,zero_pow hk]

theorem p6_uniform_bound
    (C : ℝ → E) (M L γ h t₀ : ℝ) (N : ℕ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hg : 0 < γ) (hh : 0 < h)
    (ht₀ : 0 < t₀) (hN : 0 < N)
    (decay : ∀ t ≥ 0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (lip : ∀ a ≥ 0, ∀ b ≥ 0, ‖C a-C b‖ ≤ L*|a-b|)
    (t : ℝ) (ht : 0 ≤ t) :
    let δ := (1-Real.exp (-γ*h))/h
    ‖p6_response C h N t-C t‖ ≤ M/(Real.exp 1*γ*(h*N)) +
      max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀)) ∧
      ‖p6_response C h N t‖ ≤ M*Real.exp (-δ*t) := by
  rcases ht.eq_or_lt with h0 | ht
  · subst t
    simp only [p6_response_zero, sub_self, norm_zero]
    exact ⟨add_nonneg (by positivity) ((by positivity : 0 ≤ L*Real.sqrt (h*t₀)).trans
      (le_max_left _ _)), by simpa using decay 0 le_rfl⟩
  · exact p6_alltime C M L γ h t₀ N hM hL hg hh ht₀ hN decay lip t ht
theorem p6_response_probe
    (C : ℝ → E) (h t M γ : ℝ) (N : ℕ) (hh : 0<h) (ht : 0≤t)
    (hM : 0≤M)
    (decay : ∀ t ≥ 0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (p : E →L[ℝ] ℝ) :
    p (p6_response C h N t) =
      ∑' k : ℕ, poissonWeight (t/h) k * (p6_taper N k * p (C (h*k))) := by
  have hsm := (p6_exp_weight (t/h) (-γ*h)).mul_left M
  have hs : Summable (fun k : ℕ => poissonWeight (t/h) k • (p6_taper N k • C (h*k))) := by
    apply Summable.of_norm_bounded hsm.summable
    intro k
    have hw : 0 ≤ poissonWeight (t/h) k := by unfold poissonWeight; positivity
    have ha : 0 ≤ p6_taper N k := sub_nonneg.mpr (min_le_right _ _)
    have hb : p6_taper N k ≤ 1 := sub_le_self _ (le_min (by positivity) zero_le_one)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg ha]
    rw [show (k:ℝ)*(-γ*h) = -γ*(h*k) by ring, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hb).trans (decay _ (by positivity))) hw
  unfold p6_response
  rw [p.map_tsum hs]
  simp [smul_eq_mul]

theorem p6_realized_operator_bound {n d : ℕ}
    (q : Word n d → ℝ) (π : Fin (d+1) → ℝ) (C : ℝ → E)
    (probe : (Fin (d+1) → ℝ) → (Fin (d+1) → ℝ) → E →L[ℝ] ℝ)
    (M L γ h t₀ : ℝ) (hn : 1≤n) (hh : 0<h)
    (hq : ∀ w,0≤q w) (hqsum : ∑ w,q w=1)
    (hπ : ∑ a,π a=1) (hm : ∀ i a, massAt id q i a=π a)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hg : 0 < γ) (ht₀ : 0 < t₀)
    (decay : ∀ t ≥ 0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (lip : ∀ a ≥ 0, ∀ b ≥ 0, ‖C a-C b‖ ≤ L*|a-b|)
    (lag : ∀ f g, Centered π f → Centered π g → ∀ k < n+1,
      finiteInputLag q π f g k = probe f g (C (h*k))) :
    ∃ (W : Type) (hfint : Fintype W) (hdec : DecidableEq W)
        (word : W → Word n d) (p : W → ℝ),
      letI : Fintype W := hfint
      letI : DecidableEq W := hdec
      (∀ f g, Centered π f → Centered π g → ∀ t ≥ 0,
        readoutCorr word p (transition (tick (n+1) p) h t) f g =
          probe f g (p6_response C h (n+1) t)) ∧
      (∀ t ≥ 0,
        let δ := (1-Real.exp (-γ*h))/h
        ‖p6_response C h (n+1) t-C t‖ ≤ M/(Real.exp 1*γ*(h*(n+1:ℝ))) +
          max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-δ*t₀)) ∧
        ‖p6_response C h (n+1) t‖ ≤ M*Real.exp (-δ*t)) := by
  obtain ⟨W,hf,hd,word,p,_,_,_,_,_,_,_,_,_,_,_,_,_, hc⟩ :=
    finite_positive_completion q π h hn hh hq hqsum hπ hm
  letI := hf
  letI := hd
  refine ⟨W,hf,hd,word,p,?_,?_⟩
  · intro f g hf' hg' t ht
    rw [p6_response_probe C h t M γ (n+1) hh ht hM decay]
    rw [← (hc f g hf' hg' t).tsum_eq]
    apply tsum_congr
    intro k
    by_cases hk : k<n+1
    · have hle : (k:ℝ) / ((n+1:ℕ):ℝ) ≤ 1 :=
        (div_le_one (by positivity)).2 (by exact_mod_cast hk.le)
      push_cast at hle
      simp [hk, p6_taper, min_eq_left hle, lag f g hf' hg' k hk]
    · have hle : 1 ≤ (k:ℝ) / ((n+1:ℕ):ℝ) :=
        (le_div_iff₀ (by positivity)).2 (by
          simpa using (show ((n+1:ℕ):ℝ) ≤ k by exact_mod_cast Nat.le_of_not_gt hk))
      push_cast at hle
      simp [hk, p6_taper, min_eq_right hle]
  · intro t ht
    simpa only [Nat.cast_add, Nat.cast_one] using
      p6_uniform_bound C M L γ h t₀ (n+1) hM hL hg hh ht₀ (by omega) decay lip t ht
end Average
#print axioms MZCompletion.p6_realized_operator_bound
#print axioms MZCompletion.p6_uniform_bound
end MZCompletion
