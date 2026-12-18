import FA1FRingRebase
open scoped BigOperators
noncomputable section
namespace FA1FLine
open FA1FFront (End)

def cyclicP (m l : ℤ) (q t : ℝ) : End LayoutObs :=
  NormedSpace.exp ℝ (t • cyclicClockGenerator (fun i : cyclicSites m l=>i.val) q m l)

theorem actual_cyclic_P_apply {m l : ℤ} (hm : 0<m) (q t : ℝ) (f : LayoutObs)
    (x : CyclicLayout m l) :
    cyclicP m l q t f (cyclicLift m l hm x) =
      clockExpectation (fun i : cyclicSites m l=>i.val) q t
        (fun tape=>f (cyclicLift m l hm (cyclicFiniteRun hm tape x))) := by
  rw [cyclicP,cyclicClockExp_word]
  simp_rw [actual_ring_run_exact hm]

theorem cyclicP_semigroup (m l : ℤ) (q s t : ℝ) (f : LayoutObs) :
    cyclicP m l q (s+t) f=cyclicP m l q s (cyclicP m l q t f) := by
  unfold cyclicP
  rw [add_smul,NormedSpace.exp_add_of_commute
    (((Commute.refl (cyclicClockGenerator (fun i : cyclicSites m l=>i.val) q m l)).smul_left s).smul_right t),
      ContinuousLinearMap.mul_apply]

lemma cyclicP_const {m l : ℤ} (hm : 0<m) (q t k : ℝ) :
    cyclicP m l q t (BoundedContinuousFunction.const Layout k) = BoundedContinuousFunction.const Layout k := by
  ext x
  letI : Nonempty (cyclicSites m l) := ⟨⟨l,mem_cyclicSites.mpr ⟨le_rfl,by omega⟩⟩⟩
  rw [cyclicP,cyclicClockExp_word]
  change clockExpectation (fun i : cyclicSites m l=>i.val) q t (fun _=>k)=k
  simp only [clockExpectation,wordExpectation_const]
  rw [tsum_mul_right,←congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ))
    ((Fintype.card (cyclicSites m l):ℝ)*t),←Real.exp_eq_exp_ℝ,←mul_assoc,←Real.exp_add]
  simp

theorem cyclicP_mono_on_finite_lift {m l : ℤ} (hm : 0<m) {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (f g : LayoutObs)
    (H : ∀ z : CyclicLayout m l, f (cyclicLift m l hm z)≤g (cyclicLift m l hm z))
    (x : CyclicLayout m l) :
    cyclicP m l q t f (cyclicLift m l hm x)≤cyclicP m l q t g (cyclicLift m l hm x) := by
  letI : Nonempty (cyclicSites m l) := ⟨⟨l,mem_cyclicSites.mpr ⟨le_rfl,by omega⟩⟩⟩
  rw [actual_cyclic_P_apply hm,actual_cyclic_P_apply hm]
  exact clockExpectation_le_of_abs_bound _ hq hQ ht
    (poissonWordTerm_summable_bounded _ hq hQ ht (norm_nonneg f) (fun tape=>
      by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (cyclicLift m l hm (cyclicFiniteRun hm tape x))))
    (poissonWordTerm_summable_bounded _ hq hQ ht (norm_nonneg g) (fun tape=>
      by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (cyclicLift m l hm (cyclicFiniteRun hm tape x))))
    (fun tape=>H (cyclicFiniteRun hm tape x))

theorem cyclicP_rebase {m l L : ℤ} (hm : 0<m) (q t : ℝ) :
    cyclicP m l q t=cyclicP m L q t := by
  simp only [cyclicP,actual_ring_generator_chart_independent q (l:=l) (L:=L) hm]

#print axioms cyclicP_mono_on_finite_lift
#print axioms cyclicP_semigroup
end FA1FLine
