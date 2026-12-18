import WilsonParityObservable

noncomputable section
namespace WilsonUpper
open MeasureTheory WilsonTorus
open scoped BigOperators

theorem succFin_eq_add_one (n : ℕ) (hn : 0<n) (i : Fin (n+1)) :
    succFin i = i+1 := by
  apply Fin.ext
  have H : (1 : Fin (n+1)).val = 1 := by
    cases n with
    | zero => omega
    | succ m => exact Fin.val_one m
  simp only [succFin,Fin.val_add,H,succ]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have E : i.val+1 = n+1 := by omega
    rw [E,Nat.mod_self]

def vertexShift {n : ℕ} (u : Vertex n) : Vertex n ≃ Vertex n :=
  Equiv.addRight u

def edgeShift {n : ℕ} (u : Vertex n) : Edge n ≃ Edge n :=
  Equiv.prodCongr (Equiv.refl Bool) (vertexShift u)

theorem shift_curl (n : ℕ) (hn : 0<n) (u : Vertex n)
    (a : Edge n → CircleAngle) (p : Vertex n) :
    edgeCurl (a ∘ edgeShift u) p = edgeCurl a (vertexShift u p) := by
  change a (false,(p.1+u.1,p.2+u.2)) + a (true,(succFin p.1+u.1,p.2+u.2)) -
    a (false,(p.1+u.1,succFin p.2+u.2)) - a (true,(p.1+u.1,p.2+u.2)) =
    a (false,(p.1+u.1,p.2+u.2)) + a (true,(succFin (p.1+u.1),p.2+u.2)) -
    a (false,(p.1+u.1,succFin (p.2+u.2))) - a (true,(p.1+u.1,p.2+u.2))
  have H (x z : Fin (n+1)) : succFin x + z = succFin (x+z) := by
    rw [succFin_eq_add_one n hn,succFin_eq_add_one n hn]
    ac_rfl
  rw [H,H]

theorem edgeShift_Haar (n : ℕ) (u : Vertex n) :
    MeasurePreserving (fun a : Edge n → CircleAngle => a ∘ edgeShift u)
      (circleProduct (Edge n)) (circleProduct (Edge n)) := by
  have P := measurePreserving_piCongrLeft
    (fun _ : Edge n => (AddCircle.haarAddCircle : Measure CircleAngle)) (edgeShift u).symm
  convert P using 1
  funext a e
  simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,Function.comp_def]

theorem edgeShift_Gibbs (n : ℕ) (hn : 0<n) (β : ℝ) (u : Vertex n) :
    MeasurePreserving (fun a : Edge n → CircleAngle => a ∘ edgeShift u)
      (actualWilsonEdgeLaw n β) (actualWilsonEdgeLaw n β) := by
  have C : realEdgeWeight n β ∘ (fun a => a ∘ edgeShift u) = realEdgeWeight n β := by
    funext a
    simp only [Function.comp_apply, realEdgeWeight, shift_curl n hn]
    rw [(vertexShift u).sum_comp (fun p => circleCos (edgeCurl a p))]
  have hC : Measurable (realEdgeWeight n β) := by
    rw [actual_edge_weight_factor]
    exact (torusQuotientWeight_measurable _ _).comp (edgeQuotient_continuous n).measurable
  have H := tilted_measure_preserving (edgeShift_Haar n u) hC
  rwa [C] at H

#print axioms edgeShift_Gibbs
end WilsonUpper
end
