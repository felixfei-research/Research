import FA1FFiniteGrossCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open scoped BigOperators
open Set
namespace FA1FLine

def grossExponent (α t : ℝ) : ℝ := 1+Real.exp (4*t/α)

theorem grossExponent_hasDerivAt {α : ℝ} (hα : 0<α) (t : ℝ) :
    HasDerivAt (grossExponent α) (4*(grossExponent α t-1)/α) t := by
  have d := (((hasDerivAt_id t).const_mul 4).div_const α).exp.const_add 1
  convert d using 1
  simp [grossExponent];ring

theorem grossExponent_ge_two {α t : ℝ} (hα : 0<α) (ht : 0≤t) :
    2≤grossExponent α t := by
  have H : 1≤Real.exp (4*t/α) := Real.one_le_exp_iff.mpr (by positivity)
  unfold grossExponent
  linarith

theorem gross_positive_flow_bound {X : Type*} [Fintype X] (π : X→ℝ) (h : ℝ→X→ℝ)
    (dh : ℝ→X→ℝ) (energy : ℝ→ℝ) {α : ℝ} (hα : 0<α)
    (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1)
    (hpos : ∀ t≥0,∀ x,0<h t x)
    (Hder : ∀ t≥0,∀ x,HasDerivAt (fun s=>h s x) (dh t x) t)
    (HEnt : ∀ t≥0,
      (∑ x,π x*((h t x)^(grossExponent α t)*Real.log ((h t x)^(grossExponent α t)))) -
        grossMoment π h (grossExponent α) t*Real.log (grossMoment π h (grossExponent α) t) ≤ α*energy t)
    (HD : ∀ t≥0,grossEnergyMoment π h (grossExponent α) t (dh t) ≤
      -(4*(grossExponent α t-1)/(grossExponent α t)^2)*energy t)
    (s : ℝ) (hs : 0≤s) :
    grossMoment π h (grossExponent α) s ≤
      (grossMoment π h (grossExponent α) 0)^(grossExponent α s/2) := by
  let p := grossExponent α
  let A := grossMoment π h p
  let F (t : ℝ) := Real.log (A t)/p t
  have ppos (t : ℝ) (ht : 0≤t) : 0<p t := lt_of_lt_of_le (by norm_num) (grossExponent_ge_two hα ht)
  obtain ⟨x0,hx0⟩ : ∃ x,0<π x := by
    by_contra N
    push_neg at N
    have E : ∀ x,π x=0 := fun x=>le_antisymm (N x) (hπ x)
    simp [E] at Hπ
  have Apos (t : ℝ) (ht : 0≤t) : 0<A t := by
    exact (mul_pos hx0 (Real.rpow_pos_of_pos (hpos t ht x0) _)).trans_le
      (Finset.single_le_sum (f:=fun x=>π x*(h t x)^(p t))
        (fun x _=>mul_nonneg (hπ x) (Real.rpow_nonneg (hpos t ht x).le _)) (Finset.mem_univ x0))
  let pd (t : ℝ) := 4*(p t-1)/α
  let D (t : ℝ) := (pd t*(p t*grossLogMoment π h p t-A t*Real.log (A t))+
      (p t)^2*grossEnergyMoment π h p t (dh t))/((p t)^2*A t)
  have HFD (t : ℝ) (ht : 0≤t) : HasDerivAt F (D t) t :=
    grossLogNorm_hasDerivAt π h p (dh t) (grossExponent_hasDerivAt hα t) (Hder t ht)
      (hpos t ht) (ppos t ht) (Apos t ht)
  have HD0 (t : ℝ) (ht : 0≤t) : D t≤0 := by
    have H1 := HEnt t ht
    rw [grossMoment_entropy_identity π h p t (hpos t ht)] at H1
    change p t*grossLogMoment π h p t-A t*Real.log (A t)≤α*energy t at H1
    have pd0 : 0≤pd t := by
      have Hp := grossExponent_ge_two hα ht
      change 0≤4*(p t-1)/α
      exact div_nonneg (mul_nonneg (by norm_num) (by change 0≤grossExponent α t-1;linarith)) hα.le
    have H2 := mul_le_mul_of_nonneg_left H1 pd0
    have H3 := mul_le_mul_of_nonneg_left (HD t ht) (sq_nonneg (p t))
    change (p t)^2*grossEnergyMoment π h p t (dh t) ≤
      (p t)^2*(-(4*(p t-1)/(p t)^2)*energy t) at H3
    have E : pd t*(α*energy t) + (p t)^2*(-(4*(p t-1)/(p t)^2)*energy t)=0 := by
      dsimp [pd]
      field_simp [hα.ne',(ppos t ht).ne']
      <;> ring
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [H2,H3,E]) (mul_nonneg (sq_nonneg _) (Apos t ht).le)
  have HA : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht=>(HFD t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (HFD t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0≤t := interior_subset ht
      rw [(HFD t ht0).deriv]
      exact HD0 t ht0
  have B := HA (show (0:ℝ)∈Ici 0 by norm_num) (show s∈Ici 0 from hs) hs
  change Real.log (A s)/p s ≤ Real.log (A 0)/p 0 at B
  have pzero : p 0=2 := by norm_num [p,grossExponent]
  rw [pzero] at B
  have K := (div_le_iff₀ (ppos s hs)).mp B
  apply (Real.log_le_log_iff (Apos s hs) (Real.rpow_pos_of_pos (Apos 0 le_rfl) _)).mp
  rw [Real.log_rpow (Apos 0 le_rfl)]
  linarith only [K]

theorem finite_scalar_exponential_decay (u du : ℝ→ℝ) {γ : ℝ}
    (Hder : ∀ t≥0,HasDerivAt u (du t) t)
    (H : ∀ t≥0,du t≤ -2*γ*u t) (t : ℝ) (ht : 0≤t) :
    u t≤(Real.exp (-γ*t))^2*u 0 := by
  let v (s : ℝ) := Real.exp (2*γ*s)*u s
  have Hd (s : ℝ) (hs : 0≤s) :
      HasDerivAt v (Real.exp (2*γ*s)*(2*γ*u s+du s)) s := by
    convert (((hasDerivAt_id s).const_mul (2*γ)).exp.mul (Hder s hs)) using 1
    simp only [id_eq];ring
  have M : AntitoneOn v (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs=>(Hd s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (Hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0≤s := interior_subset hs
      rw [(Hd s hs0).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [H s hs0])
  have E := M (show (0:ℝ)∈Ici 0 by norm_num) (show t∈Ici 0 from ht) ht
  have E' : Real.exp (2*γ*t)*u t≤u 0 := by simpa [v] using E
  have K := mul_le_mul_of_nonneg_left E' (Real.exp_pos (-(2*γ*t))).le
  rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at K
  have R : (Real.exp (-γ*t))^2 = Real.exp (-(2*γ*t)) := by
    rw [←Real.exp_nat_mul]; congr 1;push_cast;ring
  rw [R]
  exact K

#print axioms gross_positive_flow_bound
#print axioms finite_scalar_exponential_decay
end FA1FLine
