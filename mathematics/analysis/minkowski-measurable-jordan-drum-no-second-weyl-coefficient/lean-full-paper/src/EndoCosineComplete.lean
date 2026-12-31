import EndoCompactRectLp
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1500000

theorem endo_cos_int_abs (a : ℝ) (n : ℤ) (x : ℝ) :
    Real.cos (endoFrequency a n*x) = Real.cos (endoFrequency a n.natAbs*x) := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    rw [show endoFrequency a (Int.negSucc n)*x = -(endoFrequency a (Int.negSucc n).natAbs*x) by
      simp [endoFrequency,Int.cast_negSucc];ring, Real.cos_neg]

theorem endo_rawCos_normalized {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℤ×ℤ) :
    endoRawCos a b k = (endoCosNorm a k.1.natAbs*endoCosNorm b k.2.natAbs) •
      endoRectMode a b false false (k.1.natAbs,k.2.natAbs) := by
  funext z
  rw [endoRawCos,endo_cos_int_abs a k.1 z.1,endo_cos_int_abs b k.2 z.2]
  simp only [endoRectMode,endoTrig,Bool.false_eq_true,if_false,Pi.smul_apply,smul_eq_mul,endoCos]
  field_simp [(endo_cosNorm_pos ha k.1.natAbs).ne', (endo_cosNorm_pos hb k.2.natAbs).ne']

theorem endo_cos_compactLp_mode {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℤ×ℤ) :
    endoCompactLp ha.le hb.le (endoCosCompact a b k) =
       (endoCosNorm a k.1.natAbs*endoCosNorm b k.2.natAbs) •
      endoModeLp a b false false (k.1.natAbs,k.2.natAbs) := by
  change endoCompactLp ha.le hb.le ⟨fun z => endoRawCos a b k z.val,_⟩ = _
  rw [endo_compactLp_restrict ha.le hb.le (endo_rawCos_cont a b k)]
  unfold endoModeLp
  rw [←MemLp.toLp_const_smul]
  apply (MemLp.toLp_eq_toLp_iff _ _).2
  exact ae_of_all _ (congrFun (endo_rawCos_normalized ha hb k))

theorem endo_cos_modes_unique {a b : ℝ} (ha : 0<a) (hb : 0<b) (u : EndoRectL2 a b)
    (H : ∀ k, ⟪endoModeLp a b false false k,u⟫_ℝ=0) : u=0 := by
  let L : C(EndoRectCompact a b,ℝ)→ℝ := fun f => ⟪endoCompactLp ha.le hb.le f,u⟫_ℝ
  have hL : Continuous L := (endoCompactLp ha.le hb.le).continuous.inner continuous_const
  have hspan : ∀ f ∈ endoCosSpan a b,L f=0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k,rfl⟩ := hf
      simp [L,endo_cos_compactLp_mode ha hb, real_inner_smul_left, H]
    | zero => simp [L]
    | add f g _ _ hf hg =>
      change ⟪endoCompactLp ha.le hb.le (f+g),u⟫_ℝ=0
      rw [map_add,inner_add_left]
      change L f+L g=0
      rw [hf,hg,zero_add]
    | smul c f _ hf =>
      change ⟪endoCompactLp ha.le hb.le (c • f),u⟫_ℝ=0
      rw [map_smul,real_inner_smul_left]
      change c*L f=0
      rw [hf,mul_zero]
  have hAll : ∀ f : C(EndoRectCompact a b,ℝ), L f=0 := by
    intro f
    have hc : IsClosed {f : C(EndoRectCompact a b,ℝ) | L f=0} := isClosed_eq hL continuous_const
    have hsub : ((endoCosAlgebra a b):Set C(EndoRectCompact a b,ℝ)) ⊆ {f | L f=0} :=
      fun f hf => hspan f hf
    apply closure_minimal hsub hc
    have Hm := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
        (endoCosAlgebra a b) (endo_cos_algebra_separates ha hb) f
    exact Hm
  apply endo_rect_mass_unique u
  intro φ hφ _ _
  let f : C(EndoRectCompact a b,ℝ) := ⟨fun z => φ z.val,hφ.continuous.comp continuous_subtype_val⟩
  have hh := hAll f
  change ⟪endoCompactLp ha.le hb.le f,u⟫_ℝ=0 at hh
  unfold f at hh
  rw [endo_compactLp_restrict ha.le hb.le hφ.continuous] at hh
  exact hh

#print axioms endo_cos_compactLp_mode
#print axioms endo_cos_modes_unique
end EndoConnected
