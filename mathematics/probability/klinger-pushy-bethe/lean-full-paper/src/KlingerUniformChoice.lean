import KlingerConductanceTransfer

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace PushyBethe

def uniformFiniteLaw (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α:ℝ≥0∞)⁻¹ • Measure.count

instance uniformFiniteLaw_prob (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : IsProbabilityMeasure (uniformFiniteLaw α) where
  measure_univ := by
    unfold uniformFiniteLaw
    rw [Measure.smul_apply,←Finset.coe_univ,Measure.count_apply_finset]
    simp [ENNReal.inv_mul_cancel]

theorem uniformFiniteLaw_set {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : Set α) [Fintype S] :
    uniformFiniteLaw α S=(Fintype.card S:ℝ≥0∞)/(Fintype.card α:ℝ≥0∞) := by
  unfold uniformFiniteLaw
  rw [Measure.smul_apply,Measure.count_apply_finite S (Set.toFinite S)]
  simp [div_eq_mul_inv,mul_comm]

def uniformIndex {M d : ℕ} (h : 0<d) (z : Fin M) : Fin d := ⟨z.val%d,Nat.mod_lt _ h⟩

theorem uniformIndex_card {M d : ℕ} (hM : 0<M) (h : 0<d) (hd:d∣M) (i : Fin d) :
    Nat.card {z : Fin M // uniformIndex h z=i}=M/d := by
  obtain ⟨k,rfl⟩:=hd
  have hk : 0<k := by
    by_contra! hn
    have he:k=0:=by omega
    simp [he] at hM
  let E : Fin k×Fin d≃Fin (d*k) := (finProdFinEquiv : Fin k×Fin d≃Fin (k*d)).trans (finCongr (Nat.mul_comm k d))
  have hE (j : Fin k) (a : Fin d) : uniformIndex h (E (j,a))=a := by
    apply Fin.ext
    change (a.val+d*j.val)%d=a.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
  let F : Fin k≃{z : Fin (d*k) // uniformIndex h z=i} := by
    refine ⟨fun j=>⟨E (j,i),hE j i⟩,fun z=>(E.symm z.val).1,?_,?_⟩
    · intro j; simp
    · intro z
      apply Subtype.ext
      have hh := hE (E.symm z.val).1 (E.symm z.val).2
      rw [show E ((E.symm z.val).1,(E.symm z.val).2)=z.val by simp,z.property] at hh
      change E ((E.symm z.val).1,i)=z.val
      calc
        _=E ((E.symm z.val).1,(E.symm z.val).2) := congrArg (fun a=>E ((E.symm z.val).1,a)) hh
        _=_ := by simp
  rw [←Nat.card_congr F]
  simp [Nat.mul_div_cancel_left _ h]

theorem uniformIndex_singleton {M d : ℕ} (hM : 0<M) (h : 0<d) (hd:d∣M) (i : Fin d) :
    uniformFiniteLaw (Fin M) {z | uniformIndex h z=i}=(d:ℝ≥0∞)⁻¹ := by
  classical
  haveI : Fintype {z : Fin M | uniformIndex h z=i} := Fintype.ofFinite _
  rw [uniformFiniteLaw_set,←Nat.card_eq_fintype_card,Fintype.card_fin]
  change (Nat.card {z : Fin M // uniformIndex h z=i}:ℝ≥0∞)/M=_
  rw [uniformIndex_card hM h hd]
  obtain ⟨k,rfl⟩:=hd
  have hk : 0<k := by
    by_contra! hn
    have he:k=0:=by omega
    simp [he] at hM
  rw [Nat.mul_div_cancel_left _ h,Nat.cast_mul,div_eq_mul_inv,ENNReal.mul_inv]
  all_goals simp [ENNReal.mul_inv_cancel,show (k:ℝ≥0∞)≠0 by exact_mod_cast hk.ne',mul_assoc,mul_comm,mul_left_comm,ENNReal.natCast_ne_top]

#print axioms uniformIndex_singleton
end PushyBethe
