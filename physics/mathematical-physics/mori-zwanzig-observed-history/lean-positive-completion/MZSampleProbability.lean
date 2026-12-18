import MZFiniteHoeffding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped BigOperators
namespace MZSample

noncomputable def iidMass {A : Type*} (B : ℕ) (q : A → ℝ) (w : Fin B → A) : ℝ :=
  ∏ i, q (w i)

theorem iid_mass_nonneg {A : Type*} (B : ℕ) (q : A → ℝ) (hq : ∀ a,0≤q a) (w : Fin B → A) :
    0 ≤ iidMass B q w := Finset.prod_nonneg (fun i _ => hq _)

theorem iid_mass_one {A : Type*} [Fintype A] (B : ℕ) (q : A → ℝ) (hq : ∑ a,q a=1) :
    ∑ w,iidMass B q w=1 := by
  classical
  unfold iidMass
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset A) (fun _ : Fin B => q)
  simpa [hq] using h

noncomputable def empirical {A : Type*} (B : ℕ) (f : A → ℝ) (w : Fin B → A) : ℝ :=
  (∑ i,f (w i))/B

noncomputable def iidProb {A : Type*} [Fintype A] (B : ℕ) (q : A → ℝ)
    (p : (Fin B → A) → Prop) : ℝ := by
  classical
  exact
  ∑ w, if p w then iidMass B q w else 0

theorem iid_mgf {A : Type*} [Fintype A] (B : ℕ) (q u : A → ℝ) :
    (∑ w, iidMass B q w * Real.exp (∑ i,u (w i))) =
      (∑ a,q a * Real.exp (u a))^B := by
  classical
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset A)
    (fun (_ : Fin B) a => q a * Real.exp (u a))
  simpa [iidMass,Real.exp_sum,Finset.prod_mul_distrib] using h

theorem iid_upper {A : Type*} [Fintype A] (B : ℕ) (hB : 0<B) (q f : A → ℝ)
    (hq : ∀ a,0≤q a) (hQ : ∑ a,q a=1) (hf : ∀ a,0≤f a) (hF : ∀ a,f a≤1)
    (e : ℝ) (he : 0≤e) :
    iidProb B q (fun w => (∑ a,q a*f a)+e ≤ empirical B f w) ≤ Real.exp (-(2*B*e^2)) := by
  classical
  let p := ∑ a,q a*f a
  let t := 4*e
  have ht : 0≤t := by dsimp [t]; positivity
  have hBd : (0:ℝ)<B := by exact_mod_cast hB
  have H := bounded_mgf q f hq hQ hf hF t ht
  change (∑ a,q a*Real.exp (t*(f a-p))) ≤ _ at H
  have hsum : 0 ≤ ∑ a,q a*Real.exp (t*(f a-p)) := by
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hq a) (Real.exp_nonneg _)
  have hexp : ∑ w, iidMass B q w * Real.exp (∑ i,t*(f (w i)-p)) ≤
      Real.exp (B*(t^2/8)) := by
    rw [iid_mgf B q (fun a => t*(f a-p))]
    calc
      _ ≤ (Real.exp (t^2/8))^B := pow_le_pow_left₀ hsum H _
      _ = _ := by rw [← Real.exp_nat_mul]
  have hmul : iidProb B q (fun w => p+e ≤ empirical B f w) * Real.exp (t*B*e) ≤
      Real.exp (B*(t^2/8)) := by
    unfold iidProb
    rw [Finset.sum_mul]
    apply le_trans (Finset.sum_le_sum ?_) hexp
    intro w _
    split
    · rename_i hw
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (iid_mass_nonneg B q hq _)
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ht
      unfold empirical at hw
      have hh := (le_div_iff₀ hBd).mp hw
      nlinarith
    · simp only [zero_mul]
      exact mul_nonneg (iid_mass_nonneg B q hq w) (Real.exp_nonneg _)
  change iidProb B q (fun w => p+e ≤ empirical B f w) ≤ _
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (t*B*e))).mp
  rw [←Real.exp_add]
  have hx : t*B*e+ -(2*(B:ℝ)*e^2)=B*(t^2/8) := by dsimp [t]; ring
  simpa only [hx,mul_comm (Real.exp (t*B*e))] using hmul

theorem iidProb_mono {A : Type*} [Fintype A] (B : ℕ) (q : A → ℝ) (hq : ∀ a,0≤q a)
    {p r : (Fin B → A) → Prop} (h : ∀ w,p w → r w) : iidProb B q p ≤ iidProb B q r := by
  classical
  unfold iidProb
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : p w
  · simp [hp,h w hp]
  · by_cases hr : r w <;> simp [hp,hr,iid_mass_nonneg B q hq w]

theorem iidProb_or {A : Type*} [Fintype A] (B : ℕ) (q : A → ℝ) (hq : ∀ a,0≤q a)
    (p r : (Fin B → A) → Prop) :
    iidProb B q (fun w => p w ∨ r w) ≤ iidProb B q p+iidProb B q r := by
  classical
  unfold iidProb
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : p w <;> by_cases hr : r w <;> simp [hp,hr,iid_mass_nonneg B q hq w]

theorem iidProb_exists {A K : Type*} [Fintype A] [Fintype K] (B : ℕ) (q : A → ℝ)
    (hq : ∀ a,0≤q a) (p : (Fin B → A) → K → Prop) :
    iidProb B q (fun w => ∃ k,p w k) ≤ ∑ k,iidProb B q (fun w => p w k) := by
  classical
  unfold iidProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  have hn (k : K) : 0 ≤ if p w k then iidMass B q w else 0 := by
    split <;> simp [iid_mass_nonneg B q hq w]
  by_cases h : ∃ k,p w k
  · obtain ⟨k,hk⟩ := h
    have hd := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ k)
    simpa [hk,show ∃ j,p w j from ⟨k,hk⟩] using hd
  · simp only [if_neg h]
    exact Finset.sum_nonneg fun k _ => hn k

theorem iid_two_sided {A : Type*} [Fintype A] (B : ℕ) (hB : 0<B) (q f : A → ℝ)
    (hq : ∀ a,0≤q a) (hQ : ∑ a,q a=1) (hf : ∀ a,0≤f a) (hF : ∀ a,f a≤1)
    (e : ℝ) (he : 0≤e) :
    iidProb B q (fun w => e ≤ |empirical B f w - ∑ a,q a*f a|) ≤
      2*Real.exp (-(2*B*e^2)) := by
  let p := ∑ a,q a*f a
  have hpos := iid_upper B hB q f hq hQ hf hF e he
  have hneg := iid_upper B hB q (fun a => 1-f a) hq hQ
    (fun a => sub_nonneg.mpr (hF a)) (fun a => by linarith [hf a]) e he
  have hmean : (∑ a,q a*(1-f a))=1-p := by simp [p,mul_sub,Finset.sum_sub_distrib,hQ]
  have hem (w : Fin B → A) : empirical B (fun a => 1-f a) w=1-empirical B f w := by
    unfold empirical
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp [show (B:ℝ)≠0 by exact_mod_cast hB.ne']
  simp only [hmean,hem] at hneg
  have hm := iidProb_mono B q hq
    (p := fun w => e ≤ |empirical B f w-p|)
    (r := fun w => p+e ≤ empirical B f w ∨ (1-p)+e ≤ 1-empirical B f w)
    (fun w h => by
      rcases le_abs.mp h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
  exact hm.trans ((iidProb_or B q hq _ _).trans ((add_le_add hpos hneg).trans_eq (by ring)))

noncomputable def confidenceRadius (B m : ℕ) (δ : ℝ) :=
  Real.sqrt (Real.log (2*(m:ℝ)/δ)/(2*(B:ℝ)))

/-- The finite iid simultaneous confidence statement, for an arbitrary list of
bounded features of whole sampled blocks (not independent positions). -/
theorem finite_iid_confidence {A K : Type*} [Fintype A] [Fintype K] [Nonempty K]
    (B : ℕ) (hB : 0<B) (q : A → ℝ) (hq : ∀ a,0≤q a) (hQ : ∑ a,q a=1)
    (F : K → A → ℝ) (hf : ∀ k a,0≤F k a) (hF : ∀ k a,F k a≤1)
    (δ : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) :
    iidProb B q (fun w => ∃ k, confidenceRadius B (Fintype.card K) δ <
      |empirical B (F k) w - ∑ a,q a*F k a|) ≤ δ := by
  let m := Fintype.card K
  let e := confidenceRadius B m δ
  have he : 0≤e := Real.sqrt_nonneg _
  have hm : (0:ℝ)<m := by exact_mod_cast Fintype.card_pos
  have hBd : (0:ℝ)<B := by exact_mod_cast hB
  have hp : 0<2*(m:ℝ)/δ := by positivity
  have hp1 : 1≤2*(m:ℝ)/δ := by
    apply (le_div_iff₀ hδ).mpr
    have hm1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m from Fintype.card_pos)
    linarith
  have hex : Real.exp (-(2*(B:ℝ)*e^2))=δ/(2*(m:ℝ)) := by
    have ht : -(2*(B:ℝ)*e^2) = -Real.log (2*(m:ℝ)/δ) := by
      dsimp [e,confidenceRadius]
      rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg hp1) (by positivity))]
      field_simp
    rw [ht,Real.exp_neg,Real.exp_log hp]
    field_simp
  apply (iidProb_exists B q hq _).trans
  calc
    _ ≤ ∑ _ : K,2*Real.exp (-(2*B*e^2)) := by
      apply Finset.sum_le_sum
      intro k _
      exact (iidProb_mono B q hq (fun w h => h.le)).trans
        (iid_two_sided B hB q (F k) hq hQ (hf k) (hF k) e he)
    _ = δ := by
      simp only [hex,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change (m:ℝ)*(2*(δ/(2*(m:ℝ))))=δ
      field_simp

end MZSample
