import RKUniform
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Order

open Filter
namespace RKUniform
open scoped BigOperators Matrix InnerProductSpace
abbrev Plane5 := EuclideanSpace ℝ (Fin 2)
def ac5 {n : ℕ} (A : Tableau n) (i : Fin n) : ℝ := ∑ j, A.a i j * A.c j
def triangular5 (g : ℝ → ℝ → ℝ) (t : ℝ) (u : Plane5) : Plane5 :=
  WithLp.toLp 2 ![t, g t (u 0)]
theorem stage_first_fifth {n : ℕ} (A : Tableau n) (g : ℝ → ℝ → ℝ) (h : ℝ) (i : Fin n) :
    stage A 0 h (0 : Plane5) (triangular5 g) i 0 = h^2 * ac5 A i := by
  change EuclideanSpace.proj 0 (stage A 0 h (0 : Plane5) (triangular5 g) i) = _
  rw [stage_full, map_add, map_zero, zero_add, map_smul, map_sum]
  simp [slope, triangular5, ac5, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem step_second_fifth {n : ℕ} (A : Tableau n) (g : ℝ → ℝ → ℝ) (h : ℝ) :
    step A 0 h (0 : Plane5) (triangular5 g) 1 =
      h * ∑ j, A.b j * g (A.c j * h) (h^2 * ac5 A j) := by
  change EuclideanSpace.proj 1 (step A 0 h (0 : Plane5) (triangular5 g)) = _
  rw [step, map_add, map_zero, zero_add, map_smul, map_sum]
  simp [slope, triangular5, stage_first_fifth]
#print axioms stage_first_fifth
#print axioms step_second_fifth

def orderFiveZeroStartPlane {n : ℕ} (A : Tableau n) : Prop :=
  ∀ (f : ℝ × Plane5 → Plane5) (u : ℝ → Plane5) (t : ℝ),
    ContDiff ℝ ⊤ f → f (t,u t) = 0 →
    (∀ᶠ s in nhds t, HasDerivAt u (f (s,u s)) s) →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
       ‖step A t h (u t) (fun s v => f (s,v)) - u (t+h)‖ ≤ C * h^6

theorem no_small_nonzero_monomial5 (d C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (m : ℕ)
    (hm : m < 6) (hh : ∀ h : ℝ, 0 < h → h < ε → |d * h^m| ≤ C*h^6) : d = 0 := by
  by_contra hd
  have hp : 0 < |d| := abs_pos.mpr hd
  let h : ℝ := min (ε/2) (min 1 (|d|/(2*C)))
  have hpos : 0 < h := by dsimp [h]; positivity
  have hl : h < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h₁ : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : h ≤ |d|/(2*C) := (min_le_right _ _).trans (min_le_right _ _)
  have hbound : h ^ (6-m) ≤ h := by
    conv_rhs => rw [← pow_one h]
    exact pow_le_pow_of_le_one (le_of_lt hpos) h₁ (by omega)
  have hw := hh h hpos hl
  rw [abs_mul, abs_of_pos (pow_pos hpos _), show (6:ℕ) = (6-m)+m by omega, pow_add, ← mul_assoc] at hw
  have hh' := le_of_mul_le_mul_right hw (pow_pos hpos _)
  have he : C * h ≤ |d| / 2 := by
    have eps := (le_div_iff₀ (by positivity : 0 < 2*C)).mp h₂
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hbound (le_of_lt hC)]

noncomputable def plane5Mk (x y : ℝ) : Plane5 :=
  x • (WithLp.toLp 2 ![1,0] : Plane5) + y • (WithLp.toLp 2 ![0,1] : Plane5)

@[simp] theorem plane5Mk_first (x y : ℝ) : plane5Mk x y 0 = x := by simp [plane5Mk]
@[simp] theorem plane5Mk_second (x y : ℝ) : plane5Mk x y 1 = y := by simp [plane5Mk]

theorem plane5Mk_eq (x y : ℝ) : plane5Mk x y = WithLp.toLp 2 ![x,y] := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i; fin_cases i <;> simp

theorem hasDerivAt_plane5Mk {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => plane5Mk (x s) (y s)) (plane5Mk dx dy) t := by
  exact (hx.smul_const _).add (hy.smul_const _)

theorem plane_exact_tester5 (h : ℝ) : HasDerivAt (fun x : ℝ => x^2/2) h h := by
  convert ((hasDerivAt_id h).pow 2).div_const 2 using 1 <;> simp [id] <;> ring

theorem plane_order_tester5 {n : ℕ} (A : Tableau n) (horder : orderFiveZeroStartPlane A)
    (g : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (hm : m < 6) (d : ℝ)
    (hfg : ContDiff ℝ ⊤ (fun (w : ℝ × Plane5) => plane5Mk w.1 (g w.1 (w.2 0))))
    (hg0 : g 0 0 = 0) (hy0 : y 0 = 0) (hy : ∀ t, HasDerivAt y (g t (t^2/2)) t)
    (hmodel : ∀ h, (h * ∑ j, A.b j * g (A.c j * h) (h^2 * ac5 A j)) - y h = d * h^m) :
    d = 0 := by
  let f : ℝ × Plane5 → Plane5 := fun w => plane5Mk w.1 (g w.1 (w.2 0))
  let u : ℝ → Plane5 := fun s => plane5Mk (s^2/2) (y s)
  have hdu s : HasDerivAt u (f (s,u s)) s := by
    simpa [u,f] using hasDerivAt_plane5Mk (plane_exact_tester5 s) (hy s)
  obtain ⟨C, ε, hC, hε, hB⟩ := horder f u 0 hfg (by simp [f,u,hg0,hy0,plane5Mk]) (Filter.Eventually.of_forall hdu)
  have hu : u 0 = 0 := by simp [u,hy0,plane5Mk]
  have hf : (fun s v => f (s,v)) = triangular5 g := by
    funext s v; simp [f,triangular5,plane5Mk_eq]
  apply no_small_nonzero_monomial5 d C ε hC hε m hm
  intro h hp hl
  specialize hB h hp hl
  rw [hu,hf,zero_add] at hB
  have hb := PiLp.norm_apply_le (step A 0 h (0 : Plane5) (triangular5 g) - u h) (1 : Fin 2)
  change ‖step A 0 h (0 : Plane5) (triangular5 g) 1 - u h 1‖ ≤ _ at hb
  rw [step_second_fifth] at hb
  simpa only [u,plane5Mk_second,hmodel,Real.norm_eq_abs] using hb.trans hB

theorem actual_order_five_conditions {n : ℕ} (A : Tableau n)
    (ho : orderFiveZeroStartPlane A) :
    (∑ i, A.b i * A.c i) = 1/2 ∧
    (∑ i, A.b i * A.c i * ac5 A i) = 1/8 ∧
    (∑ i, A.b i * (ac5 A i - (A.c i)^2/2)^2) = 0 := by
  have cproj : ContDiff ℝ ⊤ (fun w : ℝ × Plane5 => w.2 0) := by
    change ContDiff ℝ ⊤ (fun w : ℝ × Plane5 => EuclideanSpace.proj 0 w.2)
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply plane_order_tester5 A ho (fun t _ => t) (fun t => t^2/2) 2 (by decide)
    · unfold plane5Mk; fun_prop
    · norm_num
    · norm_num
    · intro t
      exact plane_exact_tester5 t
    · intro h
      rw [sub_mul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · ring
  · apply sub_eq_zero.mp
    apply plane_order_tester5 A ho (fun t z => t*z) (fun t => t^4/8) 4 (by decide)
    · unfold plane5Mk; fun_prop
    · norm_num
    · norm_num
    · intro t
      convert ((hasDerivAt_id t).pow 4).div_const 8 using 1 <;> simp [id] <;> ring
    · intro h
      rw [sub_mul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · ring
  · apply plane_order_tester5 A ho (fun t z => (z-t^2/2)^2) (fun _ => 0) 5 (by decide)
    · unfold plane5Mk; fun_prop
    · norm_num
    · rfl
    · intro t
      simpa using (hasDerivAt_const t (0:ℝ))
    · intro h
      rw [sub_zero, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
#print axioms actual_order_five_conditions

theorem pairing_real_eq_mulVec5 {I : Type*} [Fintype I] (D : Matrix I I ℝ) (x : I → ℝ) :
    pairing D x = x ⬝ᵥ (D *ᵥ x) := by
  unfold pairing Matrix.mulVec dotProduct
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem real_psd_kernel5 {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (x : I → ℝ) (hx : pairing S x = 0) :
    S *ᵥ x = 0 := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hS
  rw [pairing_real_eq_mulVec5, hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at hx
  have H : B *ᵥ x = 0 := by
    rw [Matrix.vecMul_conjTranspose, star_trivial] at hx
    exact dotProduct_self_eq_zero.mp hx
  rw [hB, ← Matrix.mulVec_mulVec,H, Matrix.mulVec_zero]

theorem m_pairing_real5 {n : ℕ} (A : Tableau n) (x : Fin n → ℝ) :
    pairing (fun i j => m A.a A.b i j) x =
      2 * (∑ i, A.b i * x i * ∑ j, A.a i j * x j) - (∑ i, A.b i * x i)^2 := by
  have hi (a b : ℝ) : ⟪a,b⟫_ℝ = a*b := by
    simp [RCLike.inner_apply, starRingEnd_apply, mul_comm]
  unfold pairing m
  simp_rw [hi, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hh : (∑ i, ∑ j, A.b i * A.a i j * (x i*x j)) =
      ∑ i, A.b i * x i * ∑ j, A.a i j * x j := by
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hs : (∑ i, ∑ j, A.b j * A.a j i * (x i*x j)) =
       ∑ i, ∑ j, A.b i * A.a i j * (x i*x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have ht : (∑ i, ∑ j, A.b i * A.b j * (x i*x j)) = (∑ i, A.b i*x i)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hs,hh,ht]
  ring

theorem rowDiff_dot5 {n : ℕ} (A : Tableau n) (e : Edges A) (x : Fin n → ℝ) :
    (∑ i, rowDiff A e i * x i) =
      (∑ i, A.a e.val.1 i * x i) - (∑ i, A.a e.val.2 i * x i) := by
  simp [rowDiff,sub_mul,Finset.sum_sub_distrib]

theorem basisDiff_dot5 {n : ℕ} (A : Tableau n) (e : Edges A) (x : Fin n → ℝ) :
    (∑ i, basisDiff A e i * x i) = x e.val.1 - x e.val.2 := by
  simp [basisDiff, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem zero_energy_edge5 {n : ℕ} (A : Tableau n) (ρ : ℝ) (hρ : 0 < ρ)
    (γ : Edges A → ℝ) (hγ : ∀ e, 0 ≤ γ e) (x : Fin n → ℝ)
    (hxd : ∀ e, 0 < γ e → x e.val.1 = x e.val.2)
    (hS : 0 ≤ pairing (certificate A ρ γ) x)
    (hx : pairing (fun i j => m A.a A.b i j) x = 0) :
    pairing (certificate A ρ γ) x = 0 ∧
    ∀ e, 0 < γ e → (∑ j, A.a e.val.1 j * x j) = ∑ j, A.a e.val.2 j * x j := by
  classical
  have he (e : Edges A) : γ e * pairing (q A ρ e) x =
      γ e * (ρ^2 * ‖∑ i, rowDiff A e i * x i‖^2) := by
    by_cases hh : 0 < γ e
    · rw [q_pairing, hxd e hh]; simp [smul_eq_mul]
    · have hz : γ e = 0 := le_antisymm (le_of_not_gt hh) (hγ e)
      simp [hz]
  have hn (e : Edges A) : 0 ≤ γ e * pairing (q A ρ e) x := by
    rw [he]; exact mul_nonneg (hγ e) (by positivity)
  have h := certificate_pairing A ρ γ x
  rw [hx] at h
  have hs : (∑ e, γ e * pairing (q A ρ e) x) = 0 := by
    linarith [Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) => hn e)]
  refine ⟨by linarith,fun e hge => ?_⟩
  have hc : γ e * pairing (q A ρ e) x ≤ ∑ e', γ e' * pairing (q A ρ e') x :=
    Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hn i) (Finset.mem_univ e)
  rw [hs,he,rowDiff_dot5] at hc
  by_contra hne
  have hp : 0 < γ e * (ρ ^ 2 * ‖(∑ j, A.a e.val.1 j * x j) - (∑ j, A.a e.val.2 j * x j)‖ ^ 2) := by
    exact mul_pos hge (mul_pos (pow_pos hρ _) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _))
  linarith

theorem cert_mulVec_eq_m5 {n : ℕ} (A : Tableau n) (ρ : ℝ) (γ : Edges A → ℝ)
    (x : Fin n → ℝ) (hx : ∀ e, 0 < γ e → x e.val.1 = x e.val.2)
    (ha : ∀ e, 0 < γ e → (∑ j, A.a e.val.1 j * x j) = ∑ j, A.a e.val.2 j * x j)
    (hg : ∀ e, 0 ≤ γ e) (i : Fin n) :
    ((certificate A ρ γ) *ᵥ x) i = ∑ j, m A.a A.b i j * x j := by
  unfold Matrix.mulVec dotProduct certificate
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun j e => γ e * (q A ρ e i j * x j))]
  have hzero : ∀ e : Edges A, (∑ j, γ e * (q A ρ e i j * x j)) = 0 := by
    intro e
    by_cases he : 0 < γ e
    · have hd : (∑ j, basisDiff A e j * x j) = 0 :=
        (basisDiff_dot5 A e x).trans (sub_eq_zero.mpr (hx e he))
      have hr : (∑ j, rowDiff A e j * x j) = 0 :=
        (rowDiff_dot5 A e x).trans (sub_eq_zero.mpr (ha e he))
      calc
        _ = γ e * (ρ^2 * rowDiff A e i * (∑ j, rowDiff A e j * x j)
            - basisDiff A e i * (∑ j, basisDiff A e j * x j)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [q]
          ring
        _ = 0 := by rw [hr,hd]; ring
    · have hz : γ e = 0 := le_antisymm (le_of_not_gt he) (hg e)
      simp [hz]
  simp [hzero]

theorem m_action_on_weight_zero5 {n : ℕ} (A : Tableau n) (x : Fin n → ℝ)
    (hx : ∀ j, A.b j * x j = 0) (i : Fin n) :
    (∑ j, m A.a A.b i j * x j) = A.b i * ∑ j, A.a i j * x j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold m
  calc
    (A.b i * A.a i j + A.b j * A.a j i - A.b i * A.b j) * x j =
        A.b i * (A.a i j * x j) + (A.a j i - A.b i) * (A.b j*x j) := by ring
    _ = _ := by rw [hx j]; ring


def sentinelMask5 {n : ℕ} (o : Option (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if o = some i then 0 else 1

theorem mask_vec5 {n : ℕ} (o : Option (Fin n)) (x : Fin n → ℝ) :
    (sentinelMask5 o) *ᵥ x = fun i => if o = some i then 0 else x i := by
  funext i
  by_cases hi : o = some i <;> simp [sentinelMask5,Matrix.mulVec_diagonal,hi]

theorem mask_pairing5 {n : ℕ} (o : Option (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, o = some i → x i = 0) :
    pairing ((sentinelMask5 o) * S * (sentinelMask5 o)) x = pairing S x := by
  have hfix : (sentinelMask5 o) *ᵥ x = x := by
    rw [mask_vec5]
    funext i
    by_cases hi : o = some i <;> simp [hi,hx]
  rw [pairing_real_eq_mulVec5,pairing_real_eq_mulVec5,← Matrix.mulVec_mulVec,hfix,
    ← Matrix.mulVec_mulVec, mask_vec5]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : o = some i <;> simp [hi,hx]

theorem no_order_five_psd_certificate_with_sentinel {n : ℕ} (A : Tableau n)
    (ho : orderFiveZeroStartPlane A) (ρ : ℝ) (hp : 0 < ρ)
    (hb : ∀ i, 0 ≤ A.b i) (γ : Edges A → ℝ) (hg : ∀ e, 0 ≤ γ e)
    (o : Option (Fin n)) (hz : ∀ i, o = some i → A.c i = 0 ∧ A.b i = 0) :
    ¬ ((sentinelMask5 o) * (certificate A ρ γ) * (sentinelMask5 o)).PosSemidef := by
  classical
  intro hS
  obtain ⟨h1,h2,h3⟩ := actual_order_five_conditions A ho
  let C := A.c
  let R := ac5 A
  have hc (e : Edges A) (he : 0 < γ e) : C e.val.1 = C e.val.2 := e.property.2
  have hCm : pairing (fun i j => m A.a A.b i j) C = 0 := by
    rw [m_pairing_real5]
    change 2 * (∑ i, A.b i * A.c i * ac5 A i) - (∑ i, A.b i * A.c i)^2 = 0
    rw [h1,h2]; norm_num
  have cert_nonneg (x : Fin n → ℝ) (hx : ∀ i, o = some i → x i = 0) :
      0 ≤ pairing (certificate A ρ γ) x := by
    rw [← mask_pairing5 o _ x hx]
    exact psd_pairing _ hS x
  have hr : ∀ e, 0 < γ e → R e.val.1 = R e.val.2 :=
    (zero_energy_edge5 A ρ hp γ hg C hc (cert_nonneg C (fun i hi => (hz i hi).1)) hCm).2
  let D (i j : Fin n) : Prop := ∃ e : Edges A,
    0 < γ e ∧ e.val.1 = i ∧ e.val.2 = j
  let B := Relation.EqvGen D
  have foldB (F : Fin n → ℝ) (hF : ∀ e, 0 < γ e → F e.val.1 = F e.val.2)
      {i j} (hij : B i j) : F i = F j := by
    induction hij with
    | rel i j h => obtain ⟨e,he,rfl,rfl⟩ := h; exact hF e he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hi hj => exact hi.trans hj
  let active (i : Fin n) : Prop := ∃ j, B j i ∧ 0 < A.b j
  have hclass (i j : Fin n) (hij : B i j) : active i ↔ active j := by
    constructor
    · rintro ⟨k,hk,hb⟩
      exact ⟨k,Relation.EqvGen.trans _ _ _ hk hij,hb⟩
    · rintro ⟨k,hk,hb⟩
      exact ⟨k,Relation.EqvGen.trans _ _ _ hk (Relation.EqvGen.symm _ _ hij),hb⟩
  have hactive (i : Fin n) (hi : 0 < A.b i) : active i := ⟨i,Relation.EqvGen.refl _,hi⟩
  have hrshape (i : Fin n) (hi : active i) : R i = (C i)^2/2 := by
    obtain ⟨j,hij,hbj⟩ := hi
    rw [← foldB C hc hij, ← foldB R hr hij]
    have upper := Finset.single_le_sum
      (fun k (_ : k ∈ Finset.univ) => mul_nonneg (hb k)
        (sq_nonneg (ac5 A k - A.c k ^ 2 / 2))) (Finset.mem_univ j)
    rw [h3] at upper
    by_contra hh
    have hpos := mul_pos hbj (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
    exact (not_lt_of_ge upper) hpos
  let v (i : Fin n) : ℝ := if active i then 0 else C i
  have hvd (e : Edges A) (he : 0 < γ e) : v e.val.1 = v e.val.2 := by
    have hij : B e.val.1 e.val.2 := Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩
    simp [v, hclass _ _ hij, hc e he]
  have hbv (i : Fin n) : A.b i * v i = 0 := by
    by_cases hi : 0 < A.b i
    · simp [v,hactive i hi]
    · have hz : A.b i = 0 := le_antisymm (le_of_not_gt hi) (hb i)
      simp [hz]
  have hvm : pairing (fun i j => m A.a A.b i j) v = 0 := by
    rw [m_pairing_real5]
    simp [hbv]
  have hv0 (i : Fin n) (hi : o = some i) : v i = 0 := by
    simp [v, C, (hz i hi).1]
  obtain ⟨hvs,hva⟩ := zero_energy_edge5 A ρ hp γ hg v hvd (cert_nonneg v hv0) hvm
  have hkernel := real_psd_kernel5 _ hS v ((mask_pairing5 o _ v hv0).trans hvs)
  have hvfix : (sentinelMask5 o) *ᵥ v = v := by
    rw [mask_vec5]; funext i
    by_cases hi : o = some i <;> simp [hi,hv0]
  rw [← Matrix.mulVec_mulVec,hvfix,← Matrix.mulVec_mulVec,mask_vec5] at hkernel
  have avzero (i : Fin n) (hbi : 0 < A.b i) : (∑ j, A.a i j * v j) = 0 := by
    have hi : o ≠ some i := fun hi => (ne_of_gt hbi) (hz i hi).2
    have hh := congrFun hkernel i
    simp only [if_neg hi,Pi.zero_apply] at hh
    rw [cert_mulVec_eq_m5 A ρ γ v hvd hva hg, m_action_on_weight_zero5 A v hbv] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hbi)
  let good := (Finset.univ : Finset (Fin n)).filter fun i => active i ∧ C i ≠ 0
  have hgood : good.Nonempty := by
    by_contra he
    have hz (i : Fin n) : A.b i * A.c i = 0 := by
      by_cases hbi : 0 < A.b i
      · have hi : C i = 0 := by
          by_contra hc0
          exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hactive _ hbi,hc0⟩⟩
        simp [C] at hi
        simp [hi]
      · have hi : A.b i = 0 := le_antisymm (le_of_not_gt hbi) (hb i)
        simp [hi]
    simp [hz] at h1
  let i := good.min' hgood
  have hai := (Finset.mem_filter.mp (good.min'_mem hgood)).2
  obtain ⟨j,hji,hjb⟩ := hai.1
  have heq : R i = ∑ k, A.a i k * v k := by
    unfold R ac5
    apply Finset.sum_congr rfl
    intro k _
    by_cases ha : active k
    · by_cases hk : C k = 0
      · simp [v,ha,← show C k = A.c k from rfl,hk]
      · have hki : k ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hk⟩
        have hik : i ≤ k := good.min'_le k hki
        rw [A.explicit i k hik]
        simp
    · simp [v,ha,C]
  rw [← foldB (fun i => ∑ j, A.a i j * v j) hva hji,avzero j hjb] at heq
  rw [hrshape i hai.1] at heq
  exact hai.2 (by nlinarith)
theorem no_order_five_psd_certificate {n : ℕ} (A : Tableau n)
    (ho : orderFiveZeroStartPlane A) (ρ : ℝ) (hp : 0 < ρ)
    (hb : ∀ i, 0 ≤ A.b i) (γ : Edges A → ℝ) (hg : ∀ e, 0 ≤ γ e) :
    ¬ (certificate A ρ γ).PosSemidef := by
  have hh := no_order_five_psd_certificate_with_sentinel A ho ρ hp hb γ hg none (by simp)
  simpa [sentinelMask5] using hh

def classicalOrderAtLeastFivePlane {n : ℕ} (A : Tableau n) : Prop :=
  ∀ (f : ℝ × Plane5 → Plane5) (u : ℝ → Plane5) (t : ℝ),
    ContDiff ℝ ⊤ f →
    (∀ᶠ s in nhds t, HasDerivAt u (f (s,u s)) s) →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
       ‖step A t h (u t) (fun s v => f (s,v)) - u (t+h)‖ ≤ C * h^6

theorem no_classical_order_five_uniform_certificate {n : ℕ} (A : Tableau n)
    (ho : classicalOrderAtLeastFivePlane A) (ρ : ℝ) (hp : 0 < ρ)
    (hb : ∀ i, 0 ≤ A.b i) (γ : Edges A → ℝ) (hg : ∀ e, 0 ≤ γ e) :
    ¬ (certificate A ρ γ).PosSemidef :=
  no_order_five_psd_certificate A (fun f u t hf _ hu => ho f u t hf hu) ρ hp hb γ hg

theorem sentinel_stage_sample_zero {n : ℕ} (A : Tableau n) (s : Fin n)
    (hc : A.c s = 0) (ha : ∀ j, A.a s j = 0) (t h : ℝ) (u : Plane5)
    (f : ℝ → Plane5 → Plane5) (hf : f t u = 0) :
    slope A t h u f s = 0 := by
  unfold slope
  rw [hc,stage_full]
  simpa [ha] using hf

#print axioms no_order_five_psd_certificate
#print axioms no_classical_order_five_uniform_certificate
#print axioms sentinel_stage_sample_zero
#print axioms no_order_five_psd_certificate_with_sentinel
end RKUniform