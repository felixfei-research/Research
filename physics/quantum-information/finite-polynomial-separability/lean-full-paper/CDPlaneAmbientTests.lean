import CDPlaneMinimalPieces

namespace ChenDokovic
open Set Filter
open scoped BigOperators ComplexOrder
noncomputable section

def planeEntryPolynomial (i : MultipartiteEntryIndex24 QPlane24) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (multiEntryCoord24 (qPlaneState24 0 0) i) +
  MvPolynomial.C (multiEntryCoord24 (qPlaneState24 1 0 - qPlaneState24 0 0) i)*MvPolynomial.X 0 +
  MvPolynomial.C (multiEntryCoord24 (qPlaneState24 0 1 - qPlaneState24 0 0) i)*MvPolynomial.X 1

theorem eval_planeEntryPolynomial (i : MultipartiteEntryIndex24 QPlane24) (a b : ℝ) :
    MvPolynomial.eval ![a,b] (planeEntryPolynomial i)=multiEntryCoord24 (qPlaneState24 a b) i := by
  rw [qPlane_linear_coordinatesOpen24]
  rcases i with ⟨c,x,y⟩
  cases c <;> simp [planeEntryPolynomial,multiEntryCoord24,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,mul_comm]

def restrictToActualPlane (p : MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C planeEntryPolynomial p

theorem eval_restrictToActualPlane (p : MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ) (a b : ℝ) :
    MvPolynomial.eval ![a,b] (restrictToActualPlane p) =
      MvPolynomial.eval (multiEntryCoord24 (qPlaneState24 a b)) p := by
  unfold restrictToActualPlane
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r; simp
  · funext i; exact eval_planeEntryPolynomial i a b

theorem qPlane_actual_ambient_quantified {I : Type*} [Fintype I]
    (p : I→MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ)
    (hT : ∀ M : Matrix QPlane24 QPlane24 ℂ, M.trace=1 → M.PosDef →
      (∀ S : Finset (Fin 3),(qPartialTranspose24 S M).PosDef) →
      (∀ σ : Equiv.Perm (Fin 3),qFixedCutCone σ M) →
      M∈multiSeparableCone24 (fun _ : Fin 3=>Bool) →
      ∀ j,0≤MvPolynomial.eval (multiEntryCoord24 M) (p j)) :
    ∃ E : Finset ℝ, E.card ≤ 4*∑ i,(restrictToActualPlane (p i)).totalDegree ∧
      ∀ u∈Ioo qCrossCenter24 1, u∉E →
        ∃ d>0, ∀ t∈Ioo (0:ℝ) d,
          let M := qPlaneState24 (cdArcA24 u) (cdArcB24 u+t)
          M.trace=1 ∧ M.PosDef ∧ (∀ S : Finset (Fin 3), (qPartialTranspose24 S M).PosDef) ∧
          (∀ σ : Equiv.Perm (Fin 3), qFixedCutCone σ M) ∧
          M∉multiSeparableCone24 (fun _ : Fin 3=>Bool) ∧
          ∀ j,0≤MvPolynomial.eval (multiEntryCoord24 M) (p j) := by
  have hNec (a b : ℝ) (ha : |a|<1) (hb : |b|<1)
      (hS : qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool)) :
      ∀ j,0≤MvPolynomial.eval ![a,b] (restrictToActualPlane (p j)) := by
    intro j
    rw [eval_restrictToActualPlane]
    have hP := qPlaneState24_strictPPT a b ha hb
    apply hT _ (qXState24_trace _) hP.1 hP.2 _ hS j
    apply qXState_all_fixed_cuts24
    intro i; fin_cases i
    · exact ha.le
    · exact ha.le
    · exact hb.le
    · norm_num
  obtain ⟨E,hE,hOut⟩ := qPlane_actual_quantified_arc (fun j=>restrictToActualPlane (p j)) hNec
  refine ⟨E,hE,?_⟩
  intro u hu hE'
  obtain ⟨d,hd,hD⟩ := hOut u hu hE'
  refine ⟨d,hd,?_⟩
  intro t ht
  have h := hD t ht
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro j
  rw [←eval_restrictToActualPlane]
  exact h.2.2.2.2.2 j

#print axioms qPlane_actual_ambient_quantified
end
