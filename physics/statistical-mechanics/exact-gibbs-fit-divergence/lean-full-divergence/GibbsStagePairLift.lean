import GibbsDobrushinDLR
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary
variable {k : ℕ}

def coeffExtend (a : Fin (k+1)→ℝ) (r : ℕ) : ℝ :=
  if h : r<k+1 then a ⟨r,h⟩ else 0

theorem coeffExtend_fin (a : Fin (k+1)→ℝ) (r : Fin (k+1)) :
    coeffExtend a r.val=a r := by simp [coeffExtend,r.isLt]

theorem coeffExtend_summable_abs (a : Fin (k+1)→ℝ) :
    Summable (fun r=>|coeffExtend a r|) := by
  apply summable_of_ne_finset_zero (s:=Finset.range (k+1))
  intro r h
  simp [coeffExtend,show ¬r<k+1 from by simpa using h]

theorem generalPairKernel_coeffExtend_eq (a : Fin (k+1)→ℝ) (z : ℤ) :
    generalPairKernel (coeffExtend a) z = infiniteFinitePairKernel a z := by
  funext x
  unfold generalPairKernel infiniteFinitePairKernel
  congr 1
  rw [tsum_eq_sum (s:=Finset.range (k+1)) (fun r hr=>by
    have h : ¬r<k+1 := by simpa using hr
    simp [generalPairFieldTerm,coeffExtend,h]),← Fin.sum_univ_eq_sum_range]
  simp [generalPairFieldTerm,coeffExtend_fin]
theorem generalPairHeatBathTest_coeffExtend_eq (a : Fin (k+1)→ℝ) (z : ℤ)
    (g : CompactlySupportedContinuousMap Configuration ℝ) :
    generalPairHeatBathTest (coeffExtend a) (coeffExtend_summable_abs a) z g =
      finitePairHeatBathTest a z g := by
  ext x
  change generalPairKernel (coeffExtend a) z x * g (update x z true) +
      (1-generalPairKernel (coeffExtend a) z x) * g (update x z false) =
    infiniteFinitePairKernel a z x * g (update x z true) +
      (1-infiniteFinitePairKernel a z x)*g (update x z false)
  rw [generalPairKernel_coeffExtend_eq]

theorem lift_finitePairPotential (a : Fin (k+1)→ℝ) (m : ℕ) (h : k≤m) :
    liftBlock h (finitePairPotential a) =
      finitePairPotential (fun r : Fin (m+1)=>coeffExtend a r.val) := by
  funext b
  unfold liftBlock finitePairPotential
  let s : Finset (Fin (m+1)) := (Finset.univ : Finset (Fin (k+1))).image
    (Fin.castLE (Nat.succ_le_succ h))
  have hcast (r : Fin (k+1)) :
      bond r (prefixBlock h b) = bond (Fin.castLE (Nat.succ_le_succ h) r) b :=
    congrFun (liftBlock_bond h r) b
  have hs (r : Fin (m+1)) (hr : r∉s) : ¬r.val<k+1 := by
    intro hr'
    apply hr
    exact Finset.mem_image.mpr ⟨⟨r.val,hr'⟩,Finset.mem_univ _,Fin.ext rfl⟩
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun r _ hr=>by simp [coeffExtend,hs r hr])]
  unfold s
  rw [Finset.sum_image (g:=Fin.castLE (Nat.succ_le_succ h))
    (f:=fun r : Fin (m+1) => coeffExtend a r.val*bond r b)
    (fun i _ j _ hij=>Fin.ext (congrArg (fun t : Fin (m+1)=>t.val) hij))]
  apply Finset.sum_congr rfl
  intro i _
  rw [hcast]
  change _ = coeffExtend a i.val * _
  rw [coeffExtend_fin]

theorem finitePairPotential_add_bond (a : Fin (k+1)→ℝ) (r : Fin (k+1)) (t : ℝ) :
    finitePairPotential a+t • bond r =
      finitePairPotential (fun v=>a v+(if v=r then t else 0)) := by
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,finitePairPotential,add_mul,Finset.sum_add_distrib]
  congr 1
  simp [ite_mul]
#print axioms lift_finitePairPotential
end GibbsFit.Binary

