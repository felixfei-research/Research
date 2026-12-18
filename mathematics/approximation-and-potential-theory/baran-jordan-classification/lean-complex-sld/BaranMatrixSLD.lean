import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Matrix Set
open scoped Matrix ComplexOrder
noncomputable section
namespace MatrixBaran
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def Uconj (U : Matrix.unitaryGroup n ℂ) (A : M) : M := (U:M)*A*star (U:M)

@[simp] theorem Uconj_add (U : Matrix.unitaryGroup n ℂ) (A B : M) :
    Uconj U (A+B) = Uconj U A+Uconj U B := by simp [Uconj,mul_add,add_mul]

@[simp] theorem Uconj_mul (U : Matrix.unitaryGroup n ℂ) (A B : M) :
    Uconj U (A*B) = Uconj U A*Uconj U B := by
  simp only [Uconj]
  calc
    _ = (U:M)*A*(star (U:M)*(U:M))*B*star (U:M) := by
      simp only [unitary.coe_star_mul_self,mul_one,mul_assoc]
    _ = _ := by noncomm_ring

@[simp] theorem Uconj_smul (U : Matrix.unitaryGroup n ℂ) (c : ℝ) (A : M) :
    Uconj U (c • A) = c • Uconj U A := by simp [Uconj,Matrix.mul_smul,Matrix.smul_mul]

@[simp] theorem Uconj_inv (U : Matrix.unitaryGroup n ℂ) (A : M) :
    Uconj (star U) (Uconj U A) = A := by
  change star (U:M)*((U:M)*A*star (U:M))*star (star (U:M))=A
  rw [star_star]
  calc
    _ = (star (U:M)*(U:M))*A*(star (U:M)*(U:M)) := by noncomm_ring
    _ = A := by simp

theorem Uconj_injective (U : Matrix.unitaryGroup n ℂ) : Function.Injective (Uconj U) :=
  fun _ _ h => by simpa only [Uconj_inv] using congrArg (Uconj (star U)) h

@[simp] theorem Uconj_trace (U : Matrix.unitaryGroup n ℂ) (A : M) :
    (Uconj U A).trace = A.trace := by
  rw [Uconj,Matrix.trace_mul_comm,← mul_assoc,unitary.coe_star_mul_self,one_mul]

theorem Uconj_pos (U : Matrix.unitaryGroup n ℂ) {A : M} (hA : A.PosSemidef) :
    (Uconj U A).PosSemidef := hA.mul_mul_conjTranspose_same _

theorem Uconj_hermitian (U : Matrix.unitaryGroup n ℂ) {A : M} (hA : A.IsHermitian) :
    (Uconj U A).IsHermitian := isHermitian_mul_mul_conjTranspose _ hA

def jmul (ρ A : M) : M := (1/2:ℝ) • (ρ*A+A*ρ)

@[simp] theorem Uconj_jmul (U : Matrix.unitaryGroup n ℂ) (ρ A : M) :
    Uconj U (jmul ρ A) = jmul (Uconj U ρ) (Uconj U A) := by simp [jmul]

def eigmat (h : (A:M).IsHermitian) : M :=
  diagonal (fun i => (h.eigenvalues i:ℂ))

theorem diagonalized {ρ : M} (h : ρ.IsHermitian) :
    Uconj (star h.eigenvectorUnitary) ρ = eigmat h :=
  by
    change star (h.eigenvectorUnitary:M) * ρ * star (star (h.eigenvectorUnitary:M)) = _
    rw [star_star]
    exact h.star_mul_self_mul_eq_diagonal

def divided (d : n → ℝ) (V : M) : M :=
  fun i j => 2*V i j/(d i + d j : ℝ)

theorem diagonal_sld {d : n → ℝ} (hd : ∀ i, 0 < d i) (V : M) :
    jmul (diagonal (fun i => (d i : ℂ))) (divided d V) = V := by
  ext i j
  have hh : (Complex.ofReal (d i+d j)) ≠ 0 := Complex.ofReal_ne_zero.mpr (add_pos (hd i) (hd j)).ne'
  change ((1/2:ℝ) • ((diagonal (fun i => (d i:ℂ)) * divided d V) i j
    + (divided d V * diagonal (fun i => (d i:ℂ))) i j)) = V i j
  rw [diagonal_mul,mul_diagonal]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  change _ = _
  simp only [divided] at *
  have hSum : (d i:ℂ)+(d j:ℂ) ≠ 0 := by simpa using hh
  simp only [Complex.ofReal_add]
  field_simp [hSum]
  <;> norm_num <;> ring

theorem divided_hermitian (d : n → ℝ) {V : M} (hV : V.IsHermitian) :
    (divided d V).IsHermitian := by
  change (divided d V)ᴴ = divided d V
  ext i j
  have h : star (V j i) = V i j := congr_fun (congr_fun hV.eq i) j
  simp only [conjTranspose_apply,divided,Complex.star_def,map_div₀,map_mul,Complex.conj_ofReal,
    map_ofNat,add_comm (d j) (d i)]
  rw [← Complex.star_def,h]

theorem invJordan_actual (ρ V : M) (hρ : ρ.PosDef) (hV : V.IsHermitian) :
    ∃ A : M, A.IsHermitian ∧ jmul ρ A = V := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let W := Uconj (star U) V
  let A := Uconj U (divided hρ.isHermitian.eigenvalues W)
  have hW : W.IsHermitian := Uconj_hermitian _ hV
  refine ⟨A,Uconj_hermitian _ (divided_hermitian _ hW),?_⟩
  apply Uconj_injective (star U)
  rw [Uconj_jmul,diagonalized hρ.isHermitian,show Uconj (star U) A =
    divided hρ.isHermitian.eigenvalues W from Uconj_inv _ _]
  exact diagonal_sld hρ.eigenvalues_pos W
theorem jmul_diagonal_injective {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    Function.Injective (jmul (diagonal (fun i => (d i:ℂ)))) := by
  intro A B h
  ext i j
  have hh := congr_fun (congr_fun h i) j
  change (1/2:ℝ) • ((diagonal (fun i => (d i:ℂ))*A) i j+(A*diagonal (fun i => (d i:ℂ))) i j) =
    (1/2:ℝ) • ((diagonal (fun i => (d i:ℂ))*B) i j+(B*diagonal (fun i => (d i:ℂ))) i j) at hh
  simp only [diagonal_mul,mul_diagonal,Complex.real_smul] at hh
  have hSum : (d i:ℂ)+(d j:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (hd i) (hd j)).ne'
  have hden : (↑(1/2:ℝ):ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ hSum
    (calc _ = (d i:ℂ)*A i j + A i j*(d j:ℂ) := by ring
          _ = (d i:ℂ)*B i j + B i j*(d j:ℂ) := mul_left_cancel₀ hden hh
          _ = _ := by ring)

theorem jmul_injective_of_posDef (ρ : M) (hρ : ρ.PosDef) : Function.Injective (jmul ρ) := by
  intro A B h
  apply Uconj_injective (star hρ.isHermitian.eigenvectorUnitary)
  apply jmul_diagonal_injective hρ.eigenvalues_pos
  have hh := congrArg (Uconj (star hρ.isHermitian.eigenvectorUnitary)) h
  simpa only [Uconj_jmul,diagonalized hρ.isHermitian,eigmat] using hh

def trR (X : M) : ℝ := X.trace.re

@[simp] theorem trR_add (A B : M) : trR (A+B) = trR A+trR B := by simp [trR]

@[simp] theorem trR_smul (r : ℝ) (A : M) : trR (r • A)=r*trR A := by
  simp [trR,Complex.real_smul,Complex.mul_re]

theorem trR_jmul_energy (ρ A : M) : trR (jmul ρ A * A) = trR (A*ρ*A) := by
  unfold jmul
  rw [Matrix.smul_mul,add_mul,trR_smul,trR_add]
  have hh : trR (ρ*A*A) = trR (A*ρ*A) := by
    unfold trR
    rw [Matrix.trace_mul_comm (ρ*A) A,mul_assoc A ρ A]
  rw [hh]
  ring

def density (X : M) : Prop := X.PosSemidef ∧ trR X = 1

def ellipseMatrix (ρ V : M) : Prop :=
  ∃ Q, density Q ∧ ∀ θ : ℝ, density
    ((Real.cos (θ/2))^2 • ρ + Real.sin θ • V + (Real.sin (θ/2))^2 • Q)

theorem ellipse_of_energy_le (ρ V A : M) (hρ : density ρ) (hV : trR V=0)
    (hA : A.IsHermitian) (he : jmul ρ A=V)
    (hq : trR (A*ρ*A) ≤ 1) : ellipseMatrix ρ V := by
  let q := trR (A*ρ*A)
  let Q := A*ρ*A+(1-q) • ρ
  have hp0 : (A*ρ*A).PosSemidef := by
    simpa only [hA.eq] using hρ.1.mul_mul_conjTranspose_same A
  have hQ : density Q := by
    refine ⟨hp0.add (hρ.1.smul (show 0 ≤ 1-q from sub_nonneg.mpr hq)),?_⟩
    simp only [Q,trR_add,trR_smul,hρ.2,mul_one]
    change q+(1-q)=1
    ring
  refine ⟨Q,hQ,?_⟩
  intro θ
  let c := Real.cos (θ/2)
  let s := Real.sin (θ/2)
  have hcss : c^2+s^2=1 := by unfold c s; linarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hsin : Real.sin θ = 2*c*s := by
    rw [show θ=2*(θ/2) by ring,Real.sin_two_mul]
    unfold c s
    ring
  refine ⟨?_,?_⟩
  · let B : M := c • (1:M)+s • A
    have hB : B.IsHermitian := by
      change (c • (1:M)+s • A)ᴴ = _
      rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,hA.eq]
      simp [B]
    have hP : (B*ρ*B).PosSemidef := by simpa only [hB.eq] using hρ.1.mul_mul_conjTranspose_same B
    have hEq : c^2 • ρ + Real.sin θ • V + s^2 • Q = B*ρ*B+(s^2*(1-q)) • ρ := by
      rw [← he,hsin]
      unfold B Q jmul
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_add,smul_smul]
      module
    rw [hEq]
    exact hP.add (hρ.1.smul (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hq)))
  · rw [trR_add,trR_add,trR_smul,trR_smul,trR_smul,hρ.2,hQ.2,hV]
    simpa [c,s] using hcss
theorem unit_unitAngle (c s : ℝ) (h : c^2+s^2=1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  let w : ℂ := ⟨c,s⟩
  have hw : ‖w‖=1 := by
    rw [Complex.norm_def]
    change Real.sqrt (c*c+s*s) = 1
    rw [← pow_two,← pow_two,h]
    simp
  have hn : w ≠ 0 := by intro hh; rw [hh,norm_zero] at hw; norm_num at hw
  exact ⟨Complex.arg w,by simpa [hw,w] using Complex.cos_arg hn,
    by simpa [hw,w] using Complex.sin_arg w⟩

theorem scalar_angle_test (b lam q : ℝ)
    (h : ∀ θ : ℝ, 0 ≤ (Real.cos (θ/2))^2*b+Real.sin θ*(lam*b)+(Real.sin (θ/2))^2*q) :
    lam^2*b ≤ q := by
  let R := Real.sqrt (1+lam^2)
  have hr : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR : R^2 = 1+lam^2 := Real.sq_sqrt (by positivity)
  let c := lam/R
  let s := -1/R
  have hcs : c^2+s^2=1 := by
    unfold c s
    rw [div_pow,div_pow,← add_div,hR]
    rw [neg_one_pow_two, add_comm (lam^2) 1, div_self (by positivity : 1+lam^2 ≠ 0)]
  obtain ⟨θ,hc,hs⟩ := unit_unitAngle c s hcs
  have hh := h (2*θ)
  rw [mul_div_cancel_left₀ θ two_ne_zero,Real.sin_two_mul,hc,hs] at hh
  have h0 : R^2 * (c^2*b+2*s*c*(lam*b)+s^2*q) = q-lam^2*b := by
    unfold c s
    field_simp [hr.ne']
    ring
  exact sub_nonneg.mp (h0 ▸ mul_nonneg (sq_nonneg R) hh)

theorem PSD_diag_nonneg {A : M} (hA : A.PosSemidef) (i : n) :
    0 ≤ (A i i).re := by
  have h := hA.re_dotProduct_nonneg (Pi.single i 1)
  have hs : star (Pi.single i (1:ℂ)) = (Pi.single i (1:ℂ) : n → ℂ) := by
    funext j
    by_cases hj : j=i
    · subst j; simp
    · simp [Pi.star_apply,Pi.single_eq_of_ne hj]
  rw [hs,mulVec_single_one,single_dotProduct] at h
  simpa using h

@[simp] theorem trR_unitary (U : Matrix.unitaryGroup n ℂ) (A : M) :
    trR (Uconj U A) = trR A := by simp [trR]

theorem trR_diag_sum (A : M) : trR A = ∑ i, (A i i).re := by
  simp only [trR,trace,diag,Complex.re_sum]

theorem energy_of_ellipse (ρ V A : M) (hA : A.IsHermitian) (he : jmul ρ A=V)
    (hE : ellipseMatrix ρ V) : trR (A*ρ*A) ≤ 1 := by
  obtain ⟨Q,hQ,h⟩ := hE
  let U := star hA.eigenvectorUnitary
  let D := eigmat hA
  let W := Uconj U ρ
  let Z := Uconj U Q
  have hD : Uconj U A = D := diagonalized hA
  have hV : Uconj U V = jmul W D := by rw [← he,Uconj_jmul,hD]
  have hRe (i : n) : (jmul W D i i).re = hA.eigenvalues i*(W i i).re := by
    change ((1/2:ℝ) • ((W*D) i i+(D*W) i i)).re = _
    rw [show D=diagonal (fun i => (hA.eigenvalues i:ℂ)) from rfl,mul_diagonal,diagonal_mul]
    simp [Complex.real_smul,Complex.mul_re,Complex.add_re]
    ring
  have hdiag (i : n) : (hA.eigenvalues i)^2*(W i i).re ≤ (Z i i).re := by
    apply scalar_angle_test
    intro θ
    have hp := PSD_diag_nonneg (Uconj_pos U (h θ).1) i
    rw [Uconj_add,Uconj_add,Uconj_smul,Uconj_smul,Uconj_smul,hV] at hp
    change 0 ≤ ((Real.cos (θ/2))^2 • W i i + Real.sin θ • (jmul W D i i) +
      (Real.sin (θ/2))^2 • Z i i).re at hp
    simpa only [Complex.add_re,Complex.smul_re,hRe] using hp
  rw [← trR_unitary U, Uconj_mul,Uconj_mul,hD,← show W = Uconj U ρ from rfl,
      ← hQ.2, ← trR_unitary U Q,← show Z = Uconj U Q from rfl,
      trR_diag_sum,trR_diag_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show D=diagonal (fun i => (hA.eigenvalues i:ℂ)) from rfl,mul_diagonal,diagonal_mul]
  have h := hdiag i
  simp [Complex.mul_re,pow_two] at h ⊢
  nlinarith
def basisProjector (i : n) : M := diagonal (Pi.single i (1:ℂ))

def eigenProjector {A : M} (hA : A.IsHermitian) (i : n) : M :=
  Uconj hA.eigenvectorUnitary (basisProjector i)

theorem basisProjector_psd (i : n) : (basisProjector i : M).PosSemidef := by
  apply PosSemidef.diagonal
  intro j
  by_cases h : j=i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

theorem eigenProjector_psd {A : M} (hA : A.IsHermitian) (i : n) :
    (eigenProjector hA i).PosSemidef := Uconj_pos _ (basisProjector_psd i)

theorem Uconj_sum {m : Type*} [Fintype m] (U : Matrix.unitaryGroup n ℂ) (F : m → M) :
    Uconj U (∑ i,F i) = ∑ i,Uconj U (F i) := by simp only [Uconj,Matrix.mul_sum,Matrix.sum_mul]

theorem eigenProjectors_complete {A : M} (hA : A.IsHermitian) :
    ∑ i, eigenProjector hA i = 1 := by
  have hp : ∑ i, (basisProjector i : M) = 1 := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i=j
    · subst j; simp [basisProjector,Pi.single_apply]
    · simp [basisProjector,Matrix.one_apply,diagonal_apply,hij]
  change (∑ i, Uconj hA.eigenvectorUnitary (basisProjector i)) = 1
  rw [← Uconj_sum,hp]
  simp [Uconj]

theorem eigenProjector_trace {A : M} (hA : A.IsHermitian) (i : n) (X : M) :
    trR (eigenProjector hA i*X) = (Uconj (star hA.eigenvectorUnitary) X i i).re := by
  let U := hA.eigenvectorUnitary
  rw [← trR_unitary (star U),Uconj_mul,show Uconj (star U) (eigenProjector hA i)=
    basisProjector i from Uconj_inv U _,trR_diag_sum]
  simp only [basisProjector,diagonal_mul,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp [U]
  · intro j _ hji; simp [Ne.symm hji,hji]
  · simp

theorem Uconj_posDef (U : Matrix.unitaryGroup n ℂ) {A : M} (hA : A.PosDef) :
    (Uconj U A).PosDef := by
  have hIn : Function.Injective (star (U:M)).mulVec := by
    intro x y h
    have hh := congrArg ((U:M).mulVec) h
    rw [mulVec_mulVec,mulVec_mulVec] at hh
    simpa using hh
  have hh := hA.conjTranspose_mul_mul_same hIn
  change ((star (U:M))ᴴ*A*star (U:M)).PosDef at hh
  simpa [Uconj,star_eq_conjTranspose] using hh

theorem posDef_diag_pos {A : M} (hA : A.PosDef) (i : n) : 0 < (A i i).re := by
  have hn : (Pi.single i (1:ℂ) : n → ℂ) ≠ 0 := fun he => by
    have h := congr_fun he i
    simp at h
  have h := hA.re_dotProduct_pos hn
  have hs : star (Pi.single i (1:ℂ)) = (Pi.single i (1:ℂ) : n → ℂ) := by
    funext j
    by_cases hj : j=i
    · subst j; simp
    · simp [Pi.star_apply,Pi.single_eq_of_ne hj]
  rw [hs,mulVec_single_one,single_dotProduct] at h
  simpa using h

theorem spectral_projectors_fisher_eq (ρ V A : M) (hρ : ρ.PosDef)
    (hA : A.IsHermitian) (he : jmul ρ A=V) :
    (∀ i, 0 < trR (eigenProjector hA i*ρ)) ∧
      (∑ i, (trR (eigenProjector hA i*V))^2 / trR (eigenProjector hA i*ρ)) =
        trR (V*A) := by
  let U := star hA.eigenvectorUnitary
  let W := Uconj U ρ
  let D := eigmat hA
  have hD : Uconj U A = D := diagonalized hA
  have hV : Uconj U V = jmul W D := by rw [← he,Uconj_jmul,hD]
  have hp (i : n) : 0 < (W i i).re := posDef_diag_pos (Uconj_posDef U hρ) i
  refine ⟨fun i => by rw [eigenProjector_trace]; exact hp i,?_⟩
  simp_rw [eigenProjector_trace]
  have hEnergy : trR (V*A) = trR (A*ρ*A) := by rw [← he,trR_jmul_energy]
  rw [hEnergy,← trR_unitary U, Uconj_mul,Uconj_mul,hD,← show W = Uconj U ρ from rfl,
      trR_diag_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((Uconj U V i i).re)^2/(W i i).re = _
  rw [hV]
  have hRe : (jmul W D i i).re = hA.eigenvalues i*(W i i).re := by
    change ((1/2:ℝ) • ((W*D) i i+(D*W) i i)).re = _
    rw [show D=diagonal (fun i => (hA.eigenvalues i:ℂ)) from rfl,mul_diagonal,diagonal_mul]
    simp [Complex.real_smul,Complex.mul_re,Complex.add_re]
    ring
  rw [hRe,show D=diagonal (fun i => (hA.eigenvalues i:ℂ)) from rfl,
    mul_diagonal,diagonal_mul]
  simp [Complex.mul_re]
  field_simp [(hp i).ne']

theorem matrix_Baran_Eq2 (ρ V : M) (hρ : ρ.PosDef) (h1 : trR ρ = 1)
    (hV : V.IsHermitian) (h0 : trR V = 0)
    (δ : M → ℝ) (δpos : 0 ≤ δ V)
    (δhom : ∀ t : ℝ, 0 < t → δ (t • V) = t * δ V)
    (angular_BLMR : ∀ t : ℝ, 0 < t → (δ (t • V) ≤ 1 ↔ ellipseMatrix ρ (t • V))) :
    ∃ (A : M) (hA : A.IsHermitian), jmul ρ A = V ∧
      (∀ B : M, jmul ρ B = V → B=A) ∧ δ V^2 = trR (V*A) ∧
      (∀ i, (eigenProjector hA i).PosSemidef ∧ 0 < trR (eigenProjector hA i * ρ)) ∧
      (∑ i, eigenProjector hA i) = 1 ∧
      (∑ i, (trR (eigenProjector hA i*V))^2 / trR (eigenProjector hA i*ρ)) = δ V^2 := by
  obtain ⟨A,hA,he⟩ := invJordan_actual ρ V hρ hV
  have hpos : (A*ρ*A).PosSemidef := by
    simpa only [hA.eq] using hρ.posSemidef.mul_mul_conjTranspose_same A
  have hval : trR (V*A) = trR (A*ρ*A) := by rw [← he,trR_jmul_energy]
  let C := Real.sqrt (trR (A*ρ*A))
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hC2 : C^2 = trR (A*ρ*A) := by
    apply Real.sq_sqrt
    rw [trR_diag_sum]
    exact Finset.sum_nonneg fun i _ => PSD_diag_nonneg hpos i
  have hthreshold (t : ℝ) (ht : 0 < t) : t*δ V ≤ 1 ↔ t*C ≤ 1 := by
    have hj : jmul ρ (t • A) = t • V := by
      rw [← he]
      simp only [jmul,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul]
      rw [mul_comm (1/2:ℝ) t]
    have hs : (t • A).IsHermitian := by
      change (t • A)ᴴ = t • A
      rw [conjTranspose_smul,hA.eq,star_trivial]
    have hz : trR (t • V) = 0 := by rw [trR_smul,h0,mul_zero]
    have hscale : trR ((t • A)*ρ*(t • A)) = (t*C)^2 := by
      rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,trR_smul,trR_smul,hC2.symm]
      ring
    rw [← δhom t ht,angular_BLMR t ht]
    constructor
    · intro h
      have hh := energy_of_ellipse ρ (t • V) (t • A) hs hj h
      rw [hscale] at hh
      nlinarith
    · intro h
      apply ellipse_of_energy_le ρ (t • V) (t • A) ⟨hρ.posSemidef,h1⟩ hz hs hj
      rw [hscale]
      nlinarith [mul_nonneg ht.le hC0]
  have hEq : δ V = C := by
    rcases lt_trichotomy (δ V) C with h|h|h
    · let a := (δ V+C)/2
      have ha : 0 < a := by dsimp [a]; linarith
      have hl : 1/a*δ V ≤ 1 := by rw [one_div,inv_mul_eq_div]; exact (div_le_one ha).2 (by dsimp [a]; linarith)
      have hu := (hthreshold (1/a) (one_div_pos.mpr ha)).mp hl
      rw [one_div,inv_mul_eq_div] at hu
      have := (div_le_one ha).mp hu
      dsimp [a] at this
      linarith
    · exact h
    · let a := (δ V+C)/2
      have ha : 0 < a := by dsimp [a]; linarith
      have hl : 1/a*C ≤ 1 := by rw [one_div,inv_mul_eq_div]; exact (div_le_one ha).2 (by dsimp [a]; linarith)
      have hu := (hthreshold (1/a) (one_div_pos.mpr ha)).mpr hl
      rw [one_div,inv_mul_eq_div] at hu
      have := (div_le_one ha).mp hu
      dsimp [a] at this
      linarith
  have hM : δ V^2 = trR (V*A) := by rw [hEq,hC2,hval]
  obtain ⟨hP,hF⟩ := spectral_projectors_fisher_eq ρ V A hρ hA he
  exact ⟨A,hA,he,fun B hB => jmul_injective_of_posDef ρ hρ (hB.trans he.symm),hM,
    fun i => ⟨eigenProjector_psd hA i,hP i⟩,eigenProjectors_complete hA,hF.trans hM.symm⟩

end MatrixBaran
