import MZStripSubtract

open Set Filter Matrix
open scoped BigOperators Matrix.Norms.Elementwise
namespace MZResidue

/-- Iterated actual one-sided integration by parts. The array records
derivatives of the input, not prescribed Laurent coefficients. -/
theorem laplace_iterated_ibp (f : ℕ → ℝ → ℂ) (M : ℕ → ℝ) (γ : ℝ) (z : ℂ)
    (hm : ∀ k,0≤M k) (uz : 0<γ+z.re)
    (N : ℕ) (hcont : ∀ k≤N,ContinuousOn (f k) (Ici 0))
    (hd : ∀ k<N,∀ t>0,HasDerivAt (f k) (f (k+1) t) t)
    (decay : ∀ k≤N,∀ t>0,‖f k t‖≤M k * Real.exp (-γ*t)) :
    z^N * laplace (f 0) z =
      (∑ k ∈ Finset.range N, z^(N-1-k) * f k 0) + laplace (f N) z := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk => hcont k (by omega))
      (fun k hk => hd k (by omega)) (fun k hk => decay k (by omega))
    have hn :
      z * laplace (f n) z = f n 0 + laplace (f (n+1)) z :=
      laplace_ibp (f n) (f (n+1)) (M n) (M (n+1)) γ (hm n)
        (hcont n (by omega)) ((hcont (n+1) (by omega)).mono Ioi_subset_Ici_self)
        (hd n (by omega)) (decay n (by omega)) (decay (n+1) (by omega)) z uz
    rw [pow_succ',mul_assoc,h,mul_add,Finset.mul_sum,hn,Finset.sum_range_succ]
    have hs : (∑ k ∈ Finset.range n, z * (z^(n-1-k)*f k 0)) =
        ∑ k ∈ Finset.range n,z^(n+1-1-k)*f k 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show n+1-1-k = (n-1-k)+1 by omega,pow_succ',mul_assoc]
    rw [hs]
    simp
    abel

end MZResidue

open scoped Topology
namespace MZResidue

/-- The exact shifted denominators used for the high-frequency subtraction.
The analytic germ is supplied by the inverse comparison, not by assuming
an asymptotic expansion of the true inverse. -/
theorem shifted_analytic_three_terms {I : Type*} [Fintype I] [DecidableEq I]
    (Ψ : ℂ → Matrix I I ℂ) (ha : AnalyticAt ℂ Ψ 0) (b : ℝ) :
    ∃ (B : Fin 3 → Matrix I I ℂ) (C R : ℝ), 0<R ∧
      ∀ z : ℂ, R≤‖z‖ →
        ‖z⁻¹ • Ψ z⁻¹ - ∑ k : Fin 3, ((z+(b:ℂ))⁻¹)^(k.val+1) • B k‖ ≤
          C/‖z‖^4 := by
  let g := fun u : ℂ => u/(1-(b:ℂ)*u)
  have hg0 : g 0=0 := by simp [g]
  have hg : AnalyticAt ℂ g 0 := by
    exact analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
  let F := fun u : ℂ => (1-(b:ℂ)*u)⁻¹ • Ψ (g u)
  have hf : AnalyticAt ℂ F 0 := by
    have H : AnalyticAt ℂ Ψ (g 0) := by simpa [hg0] using ha
    exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).fun_inv (by simp)).smul
      (H.comp hg)
  obtain ⟨p,hp⟩ := hf
  have hBig := hp.isBigO_sub_partialSum_pow 3
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp hBig
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp hC
  let B := fun k : Fin 3 => p k.val (fun _ => (1:ℂ))
  refine ⟨B,16*|C|,max (2*|b|+1) (2/ε+1),by positivity,?_⟩
  intro z hz
  let u := (z+(b:ℂ))⁻¹
  have hzR : 2*|b|+1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzP : 0<‖z‖ := lt_of_lt_of_le (by positivity) hzR
  have hnz : z≠0 := norm_pos_iff.mp hzP
  have hhalf : ‖z‖/2 ≤ ‖z+(b:ℂ)‖ := by
    have h := norm_sub_le (z+(b:ℂ)) (b:ℂ)
    simp only [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hnza : z+(b:ℂ)≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hhalf)
  have hnu : ‖u‖ ≤ 2/‖z‖ := by
    rw [show ‖u‖=‖z+(b:ℂ)‖⁻¹ from norm_inv _]
    have H := one_div_le_one_div_of_le (show 0<‖z‖/2 by positivity) hhalf
    convert H using 1 <;> field_simp
  have hballu : u∈Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    refine hnu.trans_lt ((div_lt_iff₀ hzP).mpr ?_)
    have hh : 2/ε+1 ≤ ‖z‖ := (le_max_right _ _).trans hz
    have H := (div_lt_iff₀ hε).mp (show 2/ε<‖z‖ by linarith)
    nlinarith
  have hcan : u/(1-(b:ℂ)*u)=z⁻¹ := by
    have ht : 1-(b:ℂ)*u = z/(z+(b:ℂ)) := by
      unfold u
      field_simp <;> ring
    rw [ht,div_div_eq_mul_div]
    dsimp [u]
    field_simp
  have hterm : u • F u = z⁻¹ • Ψ z⁻¹ := by
    simp only [F,smul_smul,g,hcan,←div_eq_mul_inv]
  have hPoly : p.partialSum 3 u = ∑ k : Fin 3, u^k.val • B k := by
    unfold FormalMultilinearSeries.partialSum
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have h := (p k.val).map_smul_univ (fun _ => u) (fun _ => (1:ℂ))
    simpa [B] using h
  have hbig := hball u hballu
  simp only [zero_add,Real.norm_eq_abs,abs_pow,abs_norm] at hbig
  rw [←hterm,←show u • p.partialSum 3 u =
      (∑ k : Fin 3,u^(k.val+1) • B k) from by
        rw [hPoly,Finset.smul_sum]
        simp only [pow_succ,smul_smul,mul_comm]]
  rw [←smul_sub,norm_smul]
  calc
    _ ≤ ‖u‖ * (|C| * ‖u‖^3) := by
      gcongr
      exact hbig.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ = |C| * ‖u‖^4 := by ring
    _ ≤ |C| * (2/‖z‖)^4 := by gcongr
    _ = _ := by field_simp <;> ring

end MZResidue

open scoped Topology
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

theorem mat_norm_mul_dim (A B : Mat) :
    ‖A*B‖ ≤ (Fintype.card I:ℝ)* (‖A‖*‖B‖) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : I, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]

noncomputable def germBase (C : ℕ → ℝ → Mat) (w : ℂ) : Mat :=
  1 + w • C 1 0 + w^2 • C 2 0 + w^3 • C 3 0 + w^4 • C 4 0

theorem actual_six_ibp_matrix (C : ℕ → ℝ → Mat) (h0 : C 0 0=1) (M : ℕ → ℝ)
    (γ γ₀ : ℝ) (hg : γ₀<γ) (hM : ∀ k, 0≤M k)
    (hcont : ∀ k≤6, ∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖ ≤ M k * Real.exp (-γ*t))
    (z : ℂ) (hz : z≠0) (hstrip : -γ₀≤z.re) :
    let G := Matrix.of (fun i j => laplace (fun t => C 0 t i j) z)
    ‖z • G-germBase C z⁻¹‖ ≤ (‖C 5 0‖+M 6/(γ-γ₀))/‖z‖^5 := by
  dsimp only
  have hgap : 0<γ-γ₀ := by linarith
  have hm6 := hM 6
  have hzp : 0<‖z‖ := norm_pos_iff.mpr hz
  have hl : 0<γ+z.re := by linarith
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  let f : ℕ → ℝ → ℂ := fun k t => C k t i j
  have H := laplace_iterated_ibp f M γ z hM hl 6
    (fun k hk => hcont k hk i j) (fun k hk t ht => hd k hk i j t ht)
    (fun k hk t ht => hdec k hk i j t ht)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at H
  norm_num at H
  change ‖z*laplace (f 0) z-(germBase C z⁻¹) i j‖ ≤ _
  have he :
      z*laplace (f 0) z - (germBase C z⁻¹) i j =
        (z⁻¹)^5*(C 5 0 i j + laplace (f 6) z) := by
    simp only [germBase,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    rw [←h0]
    simp only [f] at H ⊢
    field_simp [hz]
    linear_combination H
  rw [he,norm_mul,norm_pow,norm_inv]
  have hL := laplace_norm_bound (f 6) (M 6) γ ((hcont 6 le_rfl i j).mono Ioi_subset_Ici_self)
    (hdec 6 le_rfl i j) z hl
  calc
    _ ≤ ‖z‖⁻¹^5 * (‖C 5 0 i j‖+‖laplace (f 6) z‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ ‖z‖⁻¹^5 * (‖C 5 0‖+M 6/(γ-γ₀)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Matrix.norm_entry_le_entrywise_sup_norm _)
        (hL.trans (div_le_div_of_nonneg_left (hM 6) hgap (by linarith)))) (by positivity)
    _ = _ := by simp only [inv_pow,div_eq_mul_inv]; ring

end MZResidue

open scoped Topology
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

theorem matrix_inverse_stays_bounded :
    ∃ δ > (0:ℝ), ∀ A : Mat, ‖A-1‖<δ → A.det≠0 ∧ ‖A⁻¹‖≤‖(1:Mat)‖+1 := by
  have hc : ContinuousAt (fun A : Mat => A⁻¹) (1:Mat) :=
    continuousAt_matrix_inv _ (by
      rw [Matrix.det_one]
      change ContinuousAt (fun x : ℂ => Ring.inverse x) (1:ℂ)
      simp_rw [Ring.inverse_eq_inv]
      exact continuousAt_inv₀ one_ne_zero)
  have hdet : IsOpen {A : Mat | A.det≠0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  have he : ∀ᶠ A : Mat in 𝓝 (1:Mat), A.det≠0 ∧ ‖A⁻¹-1‖<1 := by
    have ha : ∀ᶠ A : Mat in 𝓝 (1:Mat), A.det≠0 :=
      hdet.mem_nhds (show (1:Mat)∈{A : Mat | A.det≠0} from by simp)
    have hb : ∀ᶠ A : Mat in 𝓝 (1:Mat), A⁻¹ ∈ Metric.ball (1:Mat) 1 :=
      hc.tendsto.eventually (by simpa using Metric.ball_mem_nhds (1:Mat) zero_lt_one)
    exact (ha.and hb).mono (fun A h => ⟨h.1,by simpa [Metric.mem_ball,dist_eq_norm] using h.2⟩)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨δ,hδ,fun A hA => ?_⟩
  obtain ⟨hA₁,hA₂⟩ := hb A (by simpa [Metric.mem_ball,dist_eq_norm] using hA)
  refine ⟨hA₁,?_⟩
  calc
    ‖A⁻¹‖ = ‖(A⁻¹-1)+1‖ := by rw [sub_add_cancel]
    _ ≤ ‖A⁻¹-1‖+‖(1:Mat)‖ := norm_add_le _ _
    _ ≤ ‖(1:Mat)‖+1 := by linarith

theorem inverse_comparison (N A : ℂ → Mat) (γ₀ K E : ℝ)
    (hK : 0≤K) (hE : 0≤E)
    (near : ∀ z, -γ₀≤z.re → z≠0 → ‖N z-1‖≤K/‖z‖)
    (err : ∀ z, -γ₀≤z.re → z≠0 → ‖N z-A z‖≤E/‖z‖^5) :
    ∃ R>0, ∀ z, -γ₀≤z.re → R≤‖z‖ →
      (N z).det≠0 ∧ (A z).det≠0 ∧
      ‖(N z)⁻¹-(A z)⁻¹‖≤
        ((Fintype.card I:ℝ)^2*(‖(1:Mat)‖+1)^2*E)/‖z‖^5 := by
  obtain ⟨δ,hδ,hb⟩ := matrix_inverse_stays_bounded (I := I)
  let R := max 1 ((K+E)/δ+1)
  have hR : 0<R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro z hz hfar
  have hzp : 0<‖z‖ := hR.trans_le hfar
  have hzn : z≠0 := norm_pos_iff.mp hzp
  have hnear := near z hz hzn
  have herr := err z hz hzn
  have hL : (K+E)/‖z‖<δ := (div_lt_iff₀ hzp).mpr (by
    have hr := (show (K+E)/δ < ‖z‖ from lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hfar))
    have H := (div_lt_iff₀ hδ).mp hr
    nlinarith)
  have HN : ‖N z-1‖ < δ := hnear.trans_lt ((div_le_div_of_nonneg_right (by linarith) hzp.le).trans_lt hL)
  have hz1 : 1≤‖z‖ := (le_max_left _ _).trans hfar
  have HA : ‖A z-1‖<δ := by
    calc
      _ = ‖(A z-N z)+(N z-1)‖ := by congr 1; abel
      _ ≤ ‖A z-N z‖+‖N z-1‖ := norm_add_le _ _
      _ ≤ E/‖z‖^5+K/‖z‖ := add_le_add (by rwa [norm_sub_rev]) hnear
      _ ≤ (K+E)/‖z‖ := by
        rw [add_div,add_comm (K/‖z‖)]
        exact add_le_add_right (div_le_div_of_nonneg_left hE hzp (le_self_pow₀ hz1 (by decide))) _
      _ < δ := hL
  obtain ⟨hn,hnb⟩ := hb (N z) HN
  obtain ⟨ha,hab⟩ := hb (A z) HA
  refine ⟨hn,ha,?_⟩
  have heq : (N z)⁻¹-(A z)⁻¹ = ((N z)⁻¹*(A z-N z))*(A z)⁻¹ := by
    rw [mul_sub,sub_mul,mul_assoc (N z)⁻¹ (A z) (A z)⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul]
  rw [heq]
  calc
    _ ≤ (Fintype.card I:ℝ)*(‖(N z)⁻¹*(A z-N z)‖*‖(A z)⁻¹‖) := mat_norm_mul_dim _ _
    _ ≤ (Fintype.card I:ℝ)*(((Fintype.card I:ℝ)*
          ((‖(1:Mat)‖+1)*(E/‖z‖^5)))*(‖(1:Mat)‖+1)) := by
      gcongr
      exact (mat_norm_mul_dim _ _).trans (by gcongr; rwa [norm_sub_rev])
    _ = _ := by ring

end MZResidue

open scoped Topology
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

noncomputable def germTail (C : ℕ → ℝ → Mat) (w : ℂ) : Mat :=
  C 2 0 + w • C 3 0 + w^2 • C 4 0

noncomputable def germReduced (C : ℕ → ℝ → Mat) (w : ℂ) : Mat :=
  (germBase C w)⁻¹ *
    (C 1 0 * C 1 0 - germTail C w + w • (germTail C w * C 1 0))

theorem analytic_germReduced (C : ℕ → ℝ → Mat) : AnalyticAt ℂ (germReduced C) 0 := by
  have hA (i j : I) : AnalyticAt ℂ (fun w => germBase C w i j) 0 := by
    simp only [germBase,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have hi := analytic_actual_inverse hA (by simp [germBase])
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  simp only [germReduced,Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro k _
  refine ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hi i)) k).mul ?_
  simp only [germTail,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul]
  fun_prop

theorem germ_inverse_reduced (C : ℕ → ℝ → Mat) (w : ℂ)
    (hd : (germBase C w).det≠0) :
    (germBase C w)⁻¹ = 1-w • C 1 0 + w^2 • germReduced C w := by
  let A := germBase C w
  let D := C 1 0
  let V := germTail C w
  have hA : A = 1+w • D+w^2 • V := by
    simp only [A,D,V,germBase,germTail,Finset.smul_sum,smul_add,smul_smul]
    rw [show w^2*w=w^3 by ring, show w^2*w^2=w^4 by ring]
    abel
  have hmul : 1-A*(1-w • D) = w^2 • (D*D-V+w • (V*D)) := by
    rw [hA]
    simp only [mul_sub, add_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,smul_add,smul_sub,
      smul_smul,pow_two,mul_assoc]
    abel
  have h := congrArg (fun B : Mat => A⁻¹*B) hmul
  change A⁻¹ * (1 - A * (1-w • D)) =
    A⁻¹ * (w^2 • (D*D-V+w • (V*D))) at h
  have hp : A⁻¹ * (A * (1-w • D)) = 1-w • D := by
    rw [←mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd), one_mul]
  have hLeft : A⁻¹ * (1 - A * (1-w • D)) = A⁻¹ - (1-w • D) := by
    rw [mul_sub, mul_one, hp]
  rw [hLeft,Matrix.mul_smul] at h
  change A⁻¹ = 1-w • D + w^2 • (A⁻¹*(D*D-V+w • (V*D)))
  calc
    _ = (1-w • D)+(A⁻¹-(1-w • D)) := by abel
    _ = _ := by rw [h]

theorem normalized_inverse (G : Mat) (z : ℂ) (hn : (z • G).det≠0) :
    G⁻¹=z • (z • G)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul,←Matrix.smul_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)]

theorem analytic_residue_germ (C : ℕ → ℝ → Mat) (P : Finset ℂ) (r : P → Mat) :
    AnalyticAt ℂ
      (fun w => germReduced C w - ∑ p : P, (1-w*p.val)⁻¹ • r p) 0 := by
  apply (analytic_germReduced C).sub
  apply Finset.analyticAt_fun_sum
  intro p _
  exact ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).fun_inv (by simp)).smul
    analyticAt_const

theorem exact_subtracted_inverse_tail (G : ℂ → Mat) (C : ℕ → ℝ → Mat)
    (P : Finset ℂ) (r : P → Mat)
    (z : ℂ) (hz : z≠0) (hzP : z∉P)
    (hn : (z • G z).det≠0) (ha : (germBase C z⁻¹).det≠0) :
    let Ψ := fun w => germReduced C w - ∑ p : P, (1-w*p.val)⁻¹ • r p
    (((G z)⁻¹-z • (1:Mat)+C 1 0)-∑ p : P,(z-p.val)⁻¹ • r p) -
      z⁻¹ • Ψ z⁻¹ =
      z • ((z • G z)⁻¹-(germBase C z⁻¹)⁻¹) := by
  dsimp only
  have hsum :
      (∑ p : P,(z-p.val)⁻¹ • r p) =
        z⁻¹ • (∑ p : P,(1-z⁻¹*p.val)⁻¹ • r p) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hne : z-p.val≠0 := sub_ne_zero.mpr (fun he => hzP (he ▸ p.property))
    have hfac : 1-z⁻¹*p.val = z⁻¹*(z-p.val) := by field_simp
    rw [smul_smul,hfac,_root_.mul_inv_rev,inv_inv]
    congr 1
    field_simp
  have he : z • (germBase C z⁻¹)⁻¹ =
      z • (1:Mat)-C 1 0+z⁻¹ • germReduced C z⁻¹ := by
    rw [germ_inverse_reduced C z⁻¹ ha,smul_add,smul_sub,smul_smul,smul_smul,
      mul_inv_cancel₀ hz,one_smul]
    have H : z * (z⁻¹)^2 = z⁻¹ := by field_simp
    rw [H]
  rw [normalized_inverse (G z) z hn,hsum,smul_sub,smul_sub,he]
  abel

end MZResidue

open scoped Topology
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

theorem three_term_actual_bound (G : ℂ → Mat) (C : ℕ → ℝ → Mat)
    (P : Finset ℂ) (r : P → Mat) (H : ℂ → Mat) (η K E b : ℝ)
    (hK : 0≤K) (hE : 0≤E) (hb : η<b)
    (hP : ∀ z, z∈P → (G z).det=0)
    (hH : ∀ z, z∉P →
      H z = (G z)⁻¹-z • (1:Mat)+C 1 0-∑ p : P,(z-p.val)⁻¹ • r p)
    (near : ∀ z, -η≤z.re → z≠0 → ‖z • G z-1‖≤K/‖z‖)
    (err : ∀ z, -η≤z.re → z≠0 → ‖z • G z-germBase C z⁻¹‖≤E/‖z‖^5) :
    ∃ (B : Fin 3 → Mat) (A R : ℝ), 0<R ∧
      ∀ z, -η≤z.re → R≤‖z‖ →
        ‖H z - ∑ k : Fin 3,((z+(b:ℂ))⁻¹)^(k.val+1) • B k‖≤A/‖z‖^4 := by
  let Ψ := fun w => germReduced C w-∑ p : P,(1-w*p.val)⁻¹ • r p
  obtain ⟨B,A₁,R₁,hR₁,hAs⟩ := shifted_analytic_three_terms Ψ (analytic_residue_germ C P r) b
  obtain ⟨R₂,hR₂,hI⟩ := inverse_comparison (fun z => z • G z) (fun z => germBase C z⁻¹)
    η K E hK hE near err
  let A₂ : ℝ := (Fintype.card I:ℝ)^2*(‖(1:Mat)‖+1)^2*E
  refine ⟨B,A₁+A₂,max R₁ R₂,hR₁.trans_le (le_max_left _ _),?_⟩
  intro z hη hR
  have hz : 0<‖z‖ := hR₁.trans_le ((le_max_left _ _).trans hR)
  have hzn : z≠0 := norm_pos_iff.mp hz
  obtain ⟨hn,ha,he⟩ := hI z hη ((le_max_right _ _).trans hR)
  have hzP : z∉P := fun hmem => by
    apply hn
    rw [Matrix.det_smul,hP z hmem,mul_zero]
  have hTail : H z-z⁻¹ • Ψ z⁻¹ = z • ((z • G z)⁻¹-(germBase C z⁻¹)⁻¹) := by
    rw [hH z hzP]
    exact exact_subtracted_inverse_tail G C P r z hzn hzP hn ha
  let S := ∑ k : Fin 3,((z+(b:ℂ))⁻¹)^(k.val+1) • B k
  change ‖H z-S‖≤_
  calc
    _ = ‖(H z-z⁻¹ • Ψ z⁻¹)+(z⁻¹ • Ψ z⁻¹-S)‖ := by congr 1; abel
    _ ≤ ‖H z-z⁻¹ • Ψ z⁻¹‖+‖z⁻¹ • Ψ z⁻¹-S‖ := norm_add_le _ _
    _ ≤ A₂/‖z‖^4 + A₁/‖z‖^4 := by
      apply add_le_add _ (hAs z ((le_max_left _ _).trans hR))
      rw [hTail,norm_smul]
      exact (mul_le_mul_of_nonneg_left he hz.le).trans_eq (by field_simp; ring)
    _ = _ := by ring

end MZResidue

open scoped Topology ComplexOrder
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

/-- The uniform large-frequency O(|z|⁻⁴) subtraction on a closed strip,
with the original six derivatives of the actual compressed response.
No inverse Fourier/Laplace contour step is assumed or concluded. -/
theorem actual_memory_strip_fourth_order (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P → ℂ → Mat) (B : ℂ → Mat)
      (T : Fin 3 → Mat) (A R₀ : ℝ), 0<η ∧ η≤γ₀ ∧ 0<R₀ ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {a | (actualG U J p.val).mulVec a=0}) ∧
      AnalyticOnNhd ℂ B {z | -η<z.re} ∧
      (∀ z,z∉P → B z = (actualG U J z)⁻¹ - z • (1:Mat) + C 1 0 -
         ∑ p : P,(z-p.val)⁻¹ • R p 0) ∧
      AnalyticOnNhd ℂ (fun z => B z-∑ k : Fin 3,((z+(b:ℂ))⁻¹)^(k.val+1) • T k)
        {z | -η<z.re} ∧
      ∀ z, -(η/2)≤z.re → R₀≤‖z‖ →
        ‖B z - ∑ k : Fin 3, ((z+(b:ℂ))⁻¹)^(k.val+1) • T k‖≤A/‖z‖^4 := by
  have horig : C 0 0=1 := by
    ext i j
    rw [hC0,compressedEntry,h0,J.inner_map_map,Matrix.one_apply]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℂ).orthonormal i j
  have hcg (z : ℂ) : Matrix.of (fun i j => laplace (fun t => C 0 t i j) z) = actualG U J z := by
    ext i j
    change laplace (fun t => C 0 t i j) z=laplace (compressedEntry U J i j) z
    simp_rw [hC0]
  obtain ⟨P,η,R,B,hη,hηγ,hP,hPSD,hBa,hB⟩ := actual_memory_analytic_remainder U J hcontU
    hcU hu h0 (M 0) (M 1) (M 2) γ γ₀ (hM 0) (hM 1) (hM 2) hγ₀ hgap
    (C 1) (C 2) (hcont 1 (by decide)) (fun i j => (hcont 2 (by decide) i j).mono Ioi_subset_Ici_self)
    (by simpa only [hC0] using hd 0 (by decide))
    (hd 1 (by decide))
    (by simpa only [hC0] using hdec 0 (by decide))
    (hdec 1 (by decide)) (hdec 2 (by decide)) (C 1 0)
  let K := ‖C 1 0‖+M 2/(γ-γ₀)
  let E₀ := ‖C 5 0‖+M 6/(γ-γ₀)
  have Hγ : 0<γ-γ₀ := sub_pos.mpr hgap
  have hm2 := hM 2
  have hm6 := hM 6
  have hK : 0≤K := by dsimp [K]; positivity
  have hE : 0≤E₀ := by dsimp [E₀]; positivity
  have hNear (z : ℂ) (hz : -(η/2)≤z.re) (hn : z≠0) :
      ‖z • actualG U J z-1‖≤K/‖z‖ := by
    rw [←hcg]
    exact high_strip_matrix (C 0) (C 1) (C 2) horig (M 0) (M 1) (M 2) γ γ₀
      (hM 0) (hM 1) (hM 2) hgap (hcont 0 (by decide)) (hcont 1 (by decide))
      (fun i j => (hcont 2 (by decide) i j).mono Ioi_subset_Ici_self)
      (hd 0 (by decide)) (hd 1 (by decide)) (hdec 0 (by decide)) (hdec 1 (by decide))
      (hdec 2 (by decide)) z (by linarith) hn
  have hErr (z : ℂ) (hz : -(η/2)≤z.re) (hn : z≠0) :
      ‖z • actualG U J z - germBase C z⁻¹‖ ≤ E₀/‖z‖^5 := by
    rw [←hcg]
    exact actual_six_ibp_matrix C horig M γ γ₀ hgap hM hcont hd hdec z hn (by linarith)
  obtain ⟨T,A,R₀,hR₀,hTail⟩ := three_term_actual_bound (actualG U J) C P (fun p => R p 0)
    B (η/2) K E₀ b hK hE (by linarith)
    (fun z hz => ((hP z).mp hz).2) hB hNear hErr
  refine ⟨P,η,R,B,T,A,R₀,hη,hηγ,hR₀,hP,hPSD,hBa,hB,?_,hTail⟩
  intro z hz
  have hh : z+(b:ℂ)≠0 := by
    intro he
    have hRe := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hRe
    change -η<z.re at hz
    linarith
  apply (hBa z hz).sub
  apply Finset.analyticAt_fun_sum
  intro k _
  have hzA : AnalyticAt ℂ (fun x : ℂ => x+(b:ℂ)) z := analyticAt_id.add analyticAt_const
  exact ((hzA.fun_inv hh).pow _).smul analyticAt_const

#print axioms actual_memory_strip_fourth_order
end MZResidue
