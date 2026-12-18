import ChargeGevreyEndpoint
open scoped InnerProductSpace
namespace CriticalChargeGevrey
variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def hamiltonianAt (oneBody repulsion : D→ₗ[ℝ] H) (g : ℝ) : D→ₗ[ℝ] H :=
  oneBody+g • repulsion

noncomputable def thresholdOp (J oneBody repulsion : D→ₗ[ℝ] H) (gc : ℝ) : D→ₗ[ℝ] H :=
  hamiltonianAt oneBody repulsion gc+(1/2:ℝ) • J

theorem physical_shift_operator (J oneBody repulsion : D→ₗ[ℝ] H) (gc z : ℝ) (v : D) :
    thresholdOp J oneBody repulsion gc v + z • (-repulsion) v =
      hamiltonianAt oneBody repulsion (gc-z) v+(1/2:ℝ) • J v := by
  simp [thresholdOp,hamiltonianAt,sub_smul,smul_neg]
  abel

theorem physical_shift_eigenpair (J oneBody repulsion : D→ₗ[ℝ] H) (gc z E : ℝ) (φ : H)
    (h : ∀ v : D,⟪φ,hamiltonianAt oneBody repulsion (gc-z) v⟫_ℝ = E*⟪φ,J v⟫_ℝ) :
    ∀ v : D,⟪φ,thresholdOp J oneBody repulsion gc v + z • (-repulsion) v⟫_ℝ =
      (E+1/2)*⟪φ,J v⟫_ℝ := by
  intro v
  rw [physical_shift_operator,inner_add_right,real_inner_smul_right,h v,add_mul]

theorem physical_integer_power_and_optimized
    (J oneBody repulsion : D→ₗ[ℝ] H) (gc : ℝ) (E : ℝ→ℝ) (φ : ℝ→H)
    (u : ℕ→D) (e : ℕ→ℝ) (w F : ℝ→ℕ→ℝ) {a C S M r : ℝ}
    (h : CoulombBoundBranch J (thresholdOp J oneBody repulsion gc) (-repulsion)
      u e φ (fun z=>E (gc-z)+1/2) w F a C S M r) :
    ∃ C' c₀ r' B c : ℝ, 0<C' ∧ 0<c₀ ∧ 0<r' ∧ 0<B ∧ 0<c ∧
      (∀ j : ℕ,0<j→|e j|≤(C')^(j+1)*(j.factorial:ℝ)^2) ∧
      (∀ z,0<z→z≤r'→∀ n : ℕ,0<n→(n:ℝ)^2*z≤c₀→
        |E (gc-z)+1/2-Quasimode.Λ e z n|≤(C')^(n+1)*(n.factorial:ℝ)^2*z^(n+1)) ∧
      (∀ z,0<z→z≤r'→∃ n : ℕ,0<n ∧ (n:ℝ)^2*z≤c₀ ∧
        |E (gc-z)+1/2-Quasimode.Λ e z n|≤B*Real.exp (-c/Real.sqrt z)) := by
  let L := CoulombBoundBranch.scale a C S M
  let P := CoulombBoundBranch.optimizeScale a C S M
  let d := CoulombBoundBranch.optimizeRadius P
  let T := 4*L*(Real.exp 1)^2
  let B := 2*(S*M^2)
  let c₀ := (8*M*L)⁻¹
  let C' := 1+S*M+B+T
  let r' := min r (min 1 ((d/2)^2))
  have hL : 0<L := h.scale_pos
  have hS : 0<S := by linarith [h.sourceConstant]
  have hM : 0<M := by linarith [h.initialConstant]
  have hSM : 0≤S*M := by positivity
  have hT : 0<T := by unfold T; positivity
  have hB : 0<B := by unfold B; positivity
  have hC : 1≤C' := by unfold C'; linarith
  have hC0 : 0<C' := by linarith
  have hTle : T≤C' := by unfold C'; linarith
  have hBle : B≤C' := by unfold C'; linarith
  have hSMle : S*M≤C' := by unfold C'; linarith
  have hP : 0<P := by dsimp [P,CoulombBoundBranch.optimizeScale]; change 0<1+(8*M+4*(Real.exp 1)^2)*L; positivity
  have hd : 0<d := by unfold d CoulombBoundBranch.optimizeRadius; positivity
  have hcc : 0<c₀ := by unfold c₀; positivity
  have hr' : 0<r' := lt_min h.thresholdRadius (lt_min (by norm_num) (sq_pos_of_pos (half_pos hd)))
  have hlog : 0<Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨C',c₀,r',B,Real.log 4*d/2,hC0,hcc,hr',hB,by positivity,?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero => omega
    | succ i =>
      have H := h.coefficient_budget i
      have hBase : L*(Real.exp 1)^2≤C' := by dsimp [T] at hTle; nlinarith [mul_nonneg hL.le (sq_nonneg (Real.exp 1))]
      have hp := pow_le_pow_left₀ (by positivity : 0≤L*(Real.exp 1)^2) hBase i
      have hf : (i.factorial:ℝ)≤((i+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ i)
      refine H.trans ?_
      change S*M*(L*(Real.exp 1)^2)^i*(i.factorial:ℝ)^2 ≤ C'^(i+1+1)*((i+1).factorial:ℝ)^2
      calc
        _ ≤ (C'*C'^i)*((i+1).factorial:ℝ)^2 := mul_le_mul
          (mul_le_mul hSMle hp (by positivity) hC0.le)
          (pow_le_pow_left₀ (by positivity) hf 2) (by positivity) (by positivity)
        _ ≤ _ := by
          rw [pow_succ C' (i+1),pow_succ C' i,mul_comm C' (C'^i)]
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hC) (by positivity)
  · intro z hz hzr n hn hsmall
    have hzr₀ := hzr.trans (min_le_left _ _)
    have hs : z*(L*(n:ℝ)^2)≤1/(8*M) := by
      have hsmall' : (n:ℝ)^2*z≤1/(8*M*L) := by rw [one_div]; exact hsmall
      have H := (le_div_iff₀ (show 0<8*M*L by positivity)).1 hsmall'
      exact (le_div_iff₀ (by positivity : 0<8*M)).2 (by nlinarith)
    have H := h.fixed_order_actual_error hz hzr₀ n hn hs
    change |E (gc-z)+1/2-Quasimode.Λ e z n|≤_
    refine H.trans ?_
    change B*z*(T*z)^n*(n.factorial:ℝ)^2≤_
    calc
      _ ≤ (C'*z)*(C'*z)^n*(n.factorial:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right hBle hz.le)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hTle hz.le) _)
          (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [pow_succ C' n,pow_succ z n,mul_pow]; ring
  · intro z hz hzr
    have hzr₀ := hzr.trans (min_le_left _ _)
    have hzU := hzr.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hzD := hzr.trans ((min_le_right _ _).trans (min_le_right _ _))
    have opt := h.optimized_actual_error hz hzr₀ hzU hzD
    let n := ⌊d/Real.sqrt z⌋₊
    have Hd : (n:ℝ)*Real.sqrt z≤d := (le_div_iff₀ (Real.sqrt_pos.mpr hz)).1
      (Nat.floor_le (by positivity : 0≤d/Real.sqrt z))
    have hD : P*d^2=1/16 := by
      dsimp [d,CoulombBoundBranch.optimizeRadius]
      have H := Real.sq_sqrt hP.le
      have HS := Real.sqrt_pos.mpr hP
      field_simp
      nlinarith
    have hN := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0≤(n:ℝ)*Real.sqrt z by positivity) Hd 2) hP.le
    rw [mul_pow,Real.sq_sqrt hz.le,hD] at hN
    have hPL : 8*M*L≤P := by
      dsimp [P,CoulombBoundBranch.optimizeScale,L]
      nlinarith [mul_nonneg (sq_nonneg (Real.exp 1)) hL.le]
    have ha := mul_le_mul_of_nonneg_right hPL (show 0≤(n:ℝ)^2*z by positivity)
    have hkc : ((n:ℝ)^2*z)*(8*M*L)≤1 := by nlinarith
    exact ⟨n,opt.1,(by simpa [c₀,one_div] using (le_div_iff₀ (show 0<8*M*L by positivity)).2 hkc),opt.2⟩

end CriticalChargeGevrey
