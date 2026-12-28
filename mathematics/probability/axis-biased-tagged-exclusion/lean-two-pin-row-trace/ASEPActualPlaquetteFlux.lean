import ASEPActualPlaquettePoincare
open Finset BigOperators
namespace ASEPPlaquette
noncomputable section

def cycleFlux (n:ℕ) (f:State→ℂ) : ℂ :=
  ∑ i:Fin 4,∑ B∈sector n,if occupiedMove i B then f (lswap i B)-f B else 0

def localSkew (n:ℕ) (f g:State→ℂ) : ℂ :=
  ∑ i:Fin 4,∑ B∈sector n,if occupiedMove i B then star (g B)*f (lswap i B)-star (g (lswap i B))*f B else 0

theorem swap_sector (n:ℕ) (i:Fin 4) (B:State) (hB:B∈sector n) : lswap i B∈sector n:=by simpa [sector,lswap_card] using hB

theorem swap_sum_occ (n:ℕ) (i:Fin 4) (f:State→ℂ) :
    (∑ B∈sector n,if occupiedMove i B then f (lswap i B) else 0)=∑ B∈sector n,if vacantMove i B then f B else 0 := by
  apply Finset.sum_bij' (fun B _=>lswap i B) (fun B _=>lswap i B)
  · exact fun B h=>swap_sector n i B h
  · exact fun B h=>swap_sector n i B h
  · exact fun B _=>lswap_inv i B
  · exact fun B _=>lswap_inv i B
  · intro B h;simp [lswap_vac_occ]

theorem balance_weighted (B:State) (c:ℂ) :
    (∑ i:Fin 4, if occupiedMove i B then c else 0)=∑ i:Fin 4,if vacantMove i B then c else 0 := by
  have h : (∑ i:Fin 4,if occupiedMove i B then (1:ℂ) else 0)=∑ i:Fin 4,if vacantMove i B then (1:ℂ) else 0 := by
    exact_mod_cast actualCycleBalance B
  have he (p:Fin 4→Prop) [DecidablePred p] : (∑ i:Fin 4,if p i then c else 0)=(∑ i:Fin 4,if p i then (1:ℂ) else 0)*c:=by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i hi;split_ifs <;> simp
  rw [he (fun i=>occupiedMove i B),he (fun i=>vacantMove i B),h]

theorem cycleFlux_zero (n:ℕ) (f:State→ℂ) : cycleFlux n f=0 := by
  unfold cycleFlux
  have he : ∀ i:Fin 4, (∑ B∈sector n,if occupiedMove i B then f (lswap i B)-f B else 0)=
      (∑ B∈sector n,if occupiedMove i B then f (lswap i B) else 0)-(∑ B∈sector n,if occupiedMove i B then f B else 0) := by
    intro i;rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro B hB;split_ifs <;> simp
  simp_rw [he,swap_sum_occ,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero;intro B hB
  rw [Finset.sum_sub_distrib,balance_weighted B (f B),sub_self]

theorem localSkew_center (n:ℕ) (f g:State→ℂ) (c d:ℂ) :
    localSkew n f g=localSkew n (fun B=>f B-d) (fun B=>g B-c) := by
  have he : localSkew n f g-localSkew n (fun B=>f B-d) (fun B=>g B-c)=star c*cycleFlux n f-d*cycleFlux n (fun B=>star (g B)) := by
    unfold localSkew cycleFlux
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i hi
    apply Finset.sum_congr rfl;intro B hB
    split_ifs <;> simp [star_sub] <;> ring
  rw [cycleFlux_zero,cycleFlux_zero,mul_zero,mul_zero,sub_zero] at he
  exact sub_eq_zero.mp he

#print axioms swap_sum_occ
#print axioms cycleFlux_zero
#print axioms localSkew_center
end
end ASEPPlaquette
