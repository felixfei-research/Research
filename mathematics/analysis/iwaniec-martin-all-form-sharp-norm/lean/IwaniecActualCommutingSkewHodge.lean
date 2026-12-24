import IwaniecActualPeriodicAngle

/-! A boundary-free Hodge identity for commuting skew first differences
and exact exterior creation/contraction coefficients. This avoids an
assumed second derivative of an H¹ field: first pass through genuine
bounded commuting centered differences, then take their L² limits. -/
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_commuting_skew_Hodge_identity
    (D B C : ι→H→L[ℝ]H)
    (hD : ∀ i x y,⟪D i x,y⟫ = -⟪x,D i y⟫)
    (hDD : ∀ i j x,D i (D j x)=D j (D i x))
    (hDB : ∀ i j x,D i (B j x)=B j (D i x))
    (hDC : ∀ i j x,D i (C j x)=C j (D i x))
    (hAdj : ∀ i x y,⟪B i x,y⟫=⟪x,C i y⟫)
    (hCliff : ∀ i j x,C i (B j x)+B j (C i x)=if i=j then x else 0)
    (u v : H) :
    ⟪∑ i,B i (D i u),∑ i,B i (D i v)⟫+
      ⟪∑ i,C i (D i u),∑ i,C i (D i v)⟫=
      ∑ i,⟪D i u,D i v⟫ := by
  have hAdj' (i : ι) (x y : H) : ⟪C i x,y⟫=⟪x,B i y⟫ := by
    calc
      _ = ⟪y,C i x⟫ := real_inner_comm _ _
      _ = ⟪B i y,x⟫ := (hAdj i y x).symm
      _ = _ := real_inner_comm _ _
  have hCross (i j : ι) :
      ⟪D i u,B i (C j (D j v))⟫=⟪D j u,B i (C j (D i v))⟫ := by
    rw [hD,hD,hDB,hDC,hDB,hDC,hDD i j v]
  have h1 : ⟪∑ i,B i (D i u),∑ i,B i (D i v)⟫ =
      ∑ i,∑ j,⟪D i u,C i (B j (D j v))⟫ := by
    simp only [sum_inner,inner_sum,hAdj]
    rw [Finset.sum_comm]
  have h2 : ⟪∑ i,C i (D i u),∑ i,C i (D i v)⟫ =
      ∑ i,∑ j,⟪D i u,B j (C i (D j v))⟫ := by
    simp only [sum_inner,inner_sum,hAdj']
    simp_rw [hCross]
  rw [h1,h2,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  simp_rw [←inner_add_right,hCliff]
  have he : (∑ j,⟪D i u,if i=j then D j v else 0⟫) =
      ∑ j,if j=i then ⟪D i u,D i v⟫ else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=i
    · subst j; simp
    · simp [hj,Ne.symm hj]
  rw [he]
  simp

#print axioms IwaniecMartin.actual_commuting_skew_Hodge_identity
end IwaniecMartin

