import WilsonEdgeMap
import WilsonDerivativeLift
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace WilsonUpper
open WilsonTorus MeasureTheory Set
open scoped BigOperators

def qBasis {n : ℕ} (i : QuotientCoordinate n) (j : QuotientCoordinate n) : ℝ :=
  if j=i then 1 else 0

theorem actual_bounded_basis_lift {n : ℕ} (i : QuotientCoordinate n) :
    ∃ l : Edge n → ℝ, edgeQuotient l = qBasis i ∧ ∀ j, |l j| ≤ 1 := by
  have hL : 0<n+1 := by omega
  cases i with
  | inl p =>
    let a := p.val.1.val
    let b := p.val.2.val
    let H := hField (n+1) (deltaPlaquette a b) 0
    let V := vField (n+1) (deltaPlaquette a b) 0
    obtain ⟨hC,hH,hV,hB⟩ := actual_unit_plaquette_lift (n+1) a b hL p.val.1.isLt p.val.2.isLt
    let HH : Fin (n+1) → Fin (n+1) → ℝ := fun x y => H x y
    let VV : Fin (n+1) → Fin (n+1) → ℝ := fun x y => V x y
    let l : Edge n → ℝ := fun e => if e.1 then VV e.2.1 e.2.2 else HH e.2.1 e.2.2
    have PH : edgePeriod l false = 0 := by
      change (∑ x, HH x 0) = 0
      rw [← periodH_extend]
      convert hH using 1
      unfold periodH partialSum
      apply Finset.sum_congr rfl
      intro x hx
      simp [extend2,HH,H,Finset.mem_range.mp hx,hL]
    have PV : edgePeriod l true = 0 := by
      change (∑ y, VV 0 y) = 0
      rw [← periodV_extend]
      convert hV using 1
      unfold periodV partialSum
      apply Finset.sum_congr rfl
      intro y hy
      simp [extend2,VV,V,Finset.mem_range.mp hy,hL]
    refine ⟨l,?_,fun j => ?_⟩
    · funext j
      cases j with
      | inr t => cases t <;> simp [qBasis,edgeQuotient,PH,PV]
      | inl r =>
        change edgeCurl l r.val = qBasis (.inl p) (.inl r)
        have Hc : edgeCurl l r.val = deltaPlaquette a b r.val.1 r.val.2 := by
          simpa [edgeCurl,horizontal,vertical,l,HH,VV,succFin,H,V,curl] using
            hC r.val.1 r.val.2 r.val.1.isLt r.val.2.isLt
        rw [Hc]
        have Hz : ¬(r.val.1.val = 0 ∧ r.val.2.val = 0) := by
          intro he
          apply r.2
          exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)
        unfold deltaPlaquette qBasis
        have hEq : (r.val.1.val = a ∧ r.val.2.val = b) ↔ r=p := by
          constructor
          · intro he; exact Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
          · rintro rfl; exact ⟨rfl,rfl⟩
        by_cases hr : r=p
        · subst r
          simp only [a,b,if_pos rfl,one_mul,Sum.inl.injEq]
          repeat split <;> simp_all [a,b] <;> tauto
        · have he : ¬ (r.val.1.val = a ∧ r.val.2.val = b) := fun hh => hr (hEq.mp hh)
          simp only [Sum.inl.injEq,if_neg hr]
          split <;> split <;> split <;> split <;> simp_all
    · cases hj : j.1
      · simpa [l,hj,HH,H] using (hB j.2.1 j.2.2).1
      · simpa [l,hj,VV,V] using (hB j.2.1 j.2.2).2
  | inr t =>
    let P : ℝ := if t = false then 1 else 0
    let Q : ℝ := if t = true then 1 else 0
    let Z : ℕ → ℕ → ℝ := fun _ _ => 0
    let H := hField (n+1) Z P
    let V := vField (n+1) Z Q
    obtain ⟨hC,hH,hV,hB⟩ := actual_unit_period_lifts (n+1) hL P Q
      (by unfold P; split <;> norm_num) (by unfold Q; split <;> norm_num)
    let HH : Fin (n+1) → Fin (n+1) → ℝ := fun x y => H x y
    let VV : Fin (n+1) → Fin (n+1) → ℝ := fun x y => V x y
    let l : Edge n → ℝ := fun e => if e.1 then VV e.2.1 e.2.2 else HH e.2.1 e.2.2
    have PH : edgePeriod l false = P := by
      change (∑ x, HH x 0) = P
      rw [← periodH_extend]
      convert hH using 1
      unfold periodH partialSum
      apply Finset.sum_congr rfl
      intro x hx
      simp [extend2,HH,H,Z,Finset.mem_range.mp hx,hL]
    have PV : edgePeriod l true = Q := by
      change (∑ y, VV 0 y) = Q
      rw [← periodV_extend]
      convert hV using 1
      unfold periodV partialSum
      apply Finset.sum_congr rfl
      intro y hy
      simp [extend2,VV,V,Z,Finset.mem_range.mp hy,hL]
    refine ⟨l,?_,fun j => ?_⟩
    · funext j
      cases j with
      | inr r => cases r <;> cases t <;> simp [qBasis,edgeQuotient,PH,PV,P,Q]
      | inl r =>
        change edgeCurl l r.val = _
        simpa [edgeCurl,horizontal,vertical,l,HH,VV,succFin,H,V,Z,curl,qBasis] using
          hC r.val.1 r.val.2 r.val.1.isLt r.val.2.isLt
    · cases hj : j.1
      · simpa [l,hj,HH,H,Z] using (hB j.2.1 j.2.2).1
      · simpa [l,hj,VV,V,Z] using (hB j.2.1 j.2.2).2

#print axioms actual_bounded_basis_lift
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open WilsonTorus
open scoped BigOperators

def actualBasisLift (n : ℕ) (i : QuotientCoordinate n) : Edge n → ℝ :=
  Classical.choose (actual_bounded_basis_lift i)

theorem actualBasisLift_right (n : ℕ) (i : QuotientCoordinate n) :
    edgeQuotient (actualBasisLift n i) = qBasis i :=
  (Classical.choose_spec (actual_bounded_basis_lift i)).1

theorem actualBasisLift_bounded (n : ℕ) (i : QuotientCoordinate n) (j : Edge n) :
    |actualBasisLift n i j| ≤ 1 :=
  (Classical.choose_spec (actual_bounded_basis_lift i)).2 j

def linearEdgeQuotient (n : ℕ) : (Edge n → ℝ) →ₗ[ℝ] (QuotientCoordinate n → ℝ) where
  toAddHom := (edgeQuotient (n := n) (A := ℝ)).toAddHom
  map_smul' r a := by
    funext i
    cases i with
    | inl p =>
      change edgeCurl (r • a) p.val = r*edgeCurl a p.val
      unfold edgeCurl horizontal vertical
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    | inr t =>
      change edgePeriod (r • a) t = r * edgePeriod a t
      cases t <;> simp [edgePeriod,horizontal,vertical,Finset.mul_sum]

def linearQuotientLift (n : ℕ) : (QuotientCoordinate n → ℝ) →ₗ[ℝ] (Edge n → ℝ) where
  toFun q := ∑ i, q i • actualBasisLift n i
  map_add' q r := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r q := by simp only [Pi.smul_apply,smul_eq_mul,← smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem linearQuotientLift_right (n : ℕ) (q : QuotientCoordinate n → ℝ) :
    linearEdgeQuotient n (linearQuotientLift n q) = q := by
  have H (i : QuotientCoordinate n) :
      linearEdgeQuotient n (actualBasisLift n i) = qBasis i := actualBasisLift_right n i
  change linearEdgeQuotient n (∑ i, q i • actualBasisLift n i) = q
  rw [map_sum]
  simp_rw [map_smul,H]
  funext j
  simp [qBasis,Finset.sum_apply,Finset.sum_ite_eq]

theorem linearQuotientLift_basis (n : ℕ) (i : QuotientCoordinate n) :
    linearQuotientLift n (qBasis i) = actualBasisLift n i := by
  change (∑ j, qBasis i j • actualBasisLift n j) = _
  simp [qBasis,ite_smul]

def continuousQuotientLift (n : ℕ) :
    (QuotientCoordinate n → ℝ) →L[ℝ] (Edge n → ℝ) :=
  (linearQuotientLift n).toContinuousLinearMap

theorem actual_quotient_directional_chain (n : ℕ) (f : (Edge n → ℝ) → ℝ)
    (q : QuotientCoordinate n → ℝ) (A : (Edge n → ℝ) →L[ℝ] ℝ)
    (hA : HasFDerivAt f A (continuousQuotientLift n q)) (i : QuotientCoordinate n) :
    HasDerivAt (fun t => f (continuousQuotientLift n (Function.update q i t)))
      (A (actualBasisLift n i)) (q i) := by
  have U (t : ℝ) : Function.update q i t = q + (t-q i) • qBasis i := by
    funext j
    by_cases He : j=i <;> simp [Function.update,qBasis,He]
  have hQ : HasFDerivAt (f ∘ continuousQuotientLift n)
      (A.comp (continuousQuotientLift n)) q :=
    hA.comp q (continuousQuotientLift n).hasFDerivAt
  have hT : HasDerivAt (fun t => q+(t-q i) • qBasis i) (qBasis i) (q i) := by
    have H : HasDerivAt (fun t : ℝ => t-q i) 1 (q i) := (hasDerivAt_id (q i)).sub_const (q i)
    simpa using (H.smul_const (qBasis i : QuotientCoordinate n → ℝ)).const_add q
  have hQ' : HasFDerivAt (f ∘ continuousQuotientLift n)
      (A.comp (continuousQuotientLift n)) (q + (q i-q i) • qBasis i) := by simpa using hQ
  have hC := hQ'.comp_hasDerivAt (q i) hT
  have he : continuousQuotientLift n (qBasis i) = actualBasisLift n i :=
    linearQuotientLift_basis n i
  simpa only [U,Function.comp_def,ContinuousLinearMap.comp_apply,he] using hC

#print axioms actual_quotient_directional_chain
end WilsonUpper
end
