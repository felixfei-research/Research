import LLLChargeActivation
open Filter
open scoped BigOperators Topology
namespace LLLCharge
noncomputable section

theorem finite_slater_exists (m N : ℕ) (hN : N≤(m+1)*2) :
    ∃ ψ : (Fin N → spinOrb m) → ℂ, Antisymmetric ψ ∧ (∑ x, ‖ψ x‖^2)=1 := by
  classical
  have hf : Fintype.card (Fin N) ≤ Fintype.card (spinOrb m) := by
    change Fintype.card (Fin N) ≤ Fintype.card (Fin (m+1) × Fin 2)
    simpa using hN
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le hf)
  let A : (Fin N → spinOrb m) → Matrix (Fin N) (Fin N) ℂ := fun x => (fun i j : Fin N => if x i = e j then (1:ℂ) else 0 : Matrix (Fin N) (Fin N) ℂ)
  let f := fun x => (A x).det
  have hfe : f e = 1 := by
    have H : A e = 1 := by
      ext i j
      simp [A,Matrix.one_apply,e.injective.eq_iff]
    rw [show f e = (A e).det by rfl,H,Matrix.det_one]
  have hanti : Antisymmetric f := by
    intro p x
    change (A (x ∘ p)).det = _ * (A x).det
    change ((A x).submatrix p id).det = _
    rw [Matrix.det_permute]
  let S := ∑ x, ‖f x‖^2
  have hS : 0<S := by
    have h := Finset.single_le_sum (f := fun x => ‖f x‖^2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ (e : Fin N → spinOrb m))
    change ‖f e‖^2 ≤ S at h
    rw [hfe,norm_one,one_pow] at h
    exact lt_of_lt_of_le zero_lt_one h
  let c : ℂ := ((Real.sqrt S)⁻¹ : ℝ)
  refine ⟨fun x => c*f x,?_ ,?_⟩
  · intro p x
    change c*f (x ∘ p) = _ * (c*f x)
    rw [hanti p x]
    ring
  · simp only [norm_mul,mul_pow,← Finset.mul_sum]
    change ‖c‖^2*S = 1
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hS.le,inv_mul_cancel₀ hS.ne']

def formEnergyValues (m N : ℕ) (a : ℝ) : Set ℝ :=
  { e | ∃ ψ : (Fin N → spinOrb m) → ℂ,
      Antisymmetric ψ ∧ (∑ x, ‖ψ x‖^2)=1 ∧ e=coulombSpinEnergy a ψ }

def shiftedGroundEnergy (m N : ℕ) (a : ℝ) : ℝ :=
  sInf (formEnergyValues m N a)

/-- Sector Rayleigh ground energy of the projected Fourier model,
with its scalar class and self-interaction shifts. -/
def projectedGroundEnergy (m N : ℕ) (a b d : ℝ) : ℝ :=
  shiftedGroundEnergy m N a+b*(N:ℝ)^2-d*(N:ℝ)

theorem shiftedGroundEnergy_filling_zero (m : ℕ) (a : ℝ) (ha : 0<a) :
    shiftedGroundEnergy m (m+1) a = 0 := by
  obtain ⟨ψ,hψ,hn,he⟩ := normalized_polarized_ground m a ha
  have hmem : 0 ∈ formEnergyValues m (m+1) a := ⟨ψ,hψ,hn,he.symm⟩
  have hB : BddBelow (formEnergyValues m (m+1) a) := by
    refine ⟨0,?_⟩
    rintro x ⟨φ,_,_,rfl⟩
    exact coulombSpinEnergy_nonnegative a φ
  refine le_antisymm (csInf_le hB hmem) (le_csInf ⟨0,hmem⟩ ?_)
  rintro x ⟨φ,_,_,rfl⟩
  exact coulombSpinEnergy_nonnegative a φ

theorem shiftedGroundEnergy_lower {m N : ℕ} (a t : ℝ)
    (hN : N≤(m+1)*2)
    (h : ∀ ψ : (Fin N → spinOrb m) → ℂ, Antisymmetric ψ → (∑ x,‖ψ x‖^2)=1 →
      t≤coulombSpinEnergy a ψ) :
    t≤shiftedGroundEnergy m N a := by
  obtain ⟨ψ,hψ,hn⟩ := finite_slater_exists m N hN
  have H : (formEnergyValues m N a).Nonempty := ⟨coulombSpinEnergy a ψ,ψ,hψ,hn,rfl⟩
  exact le_csInf H (by rintro x ⟨φ,hφ,hφ',rfl⟩; exact h φ hφ hφ')

/-- The positive all-spin activation gap for the finite LLL-projected
Fourier Hamiltonian with nonnegative scalar-class shift b. -/
theorem actual_projected_LLL_ground_gap :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ m : ℕ in atTop, ∀ a L b d : ℝ,
      0<a → a≤1 → 1≤L → ((m+1:ℕ):ℝ)*a=L → ((m+1:ℕ):ℝ)*a^2=2*Real.pi → 0≤b →
      c≤projectedGroundEnergy m (m+2) a b d + projectedGroundEnergy m m a b d -
        2*projectedGroundEnergy m (m+1) a b d := by
  obtain ⟨κ,c,hκ,hc,H⟩ := actual_LLL_charge_activation
  refine ⟨2*c,mul_pos (by norm_num) hc,?_⟩
  have P : ∀ᶠ m : ℕ in atTop, 1≤κ*((m:ℝ)+1) := by
    have H := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) κ⁻¹
    filter_upwards [H] with m hm
    have K := mul_le_mul_of_nonneg_left hm hκ.le
    rw [mul_inv_cancel₀ hκ.ne'] at K
    nlinarith
  filter_upwards [H,P] with m H hm
  intro a L b d ha ha' hL hg harea hb
  have Hp : c≤shiftedGroundEnergy m (m+2) a := by
    apply shiftedGroundEnergy_lower a c (by omega)
    intro ψ hψ hn
    have E := H a L ha ha' hL hg harea (Fin (m+2)) ψ hψ hn
    have HE : |((m:ℝ)+2)-((m:ℝ)+1)| = 1 := by rw [show (m:ℝ)+2-((m:ℝ)+1)=1 by ring,abs_one]
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,HE,mul_one] at E
    exact E le_rfl hm
  have Hn : c≤shiftedGroundEnergy m m a := by
    apply shiftedGroundEnergy_lower a c (by omega)
    intro ψ hψ hn
    have E := H a L ha ha' hL hg harea (Fin m) ψ hψ hn
    have HE : |(m:ℝ)-((m:ℝ)+1)| = 1 := by rw [show (m:ℝ)-((m:ℝ)+1)= -1 by ring,abs_neg,abs_one]
    simp only [Fintype.card_fin,HE,mul_one] at E
    exact E le_rfl hm
  unfold projectedGroundEnergy
  rw [shiftedGroundEnergy_filling_zero m a ha]
  push_cast
  nlinarith only [Hp,Hn,hb]

#print axioms actual_projected_LLL_ground_gap
end
end LLLCharge
