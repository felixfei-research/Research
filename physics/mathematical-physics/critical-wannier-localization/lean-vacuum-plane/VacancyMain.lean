import VacancyLocal
noncomputable section
open scoped ENNReal InnerProductSpace
namespace WannierVacuum
open Classical

def orthoProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P : H→L[ℂ]H) : Prop :=
  (∀ x,P (P x)=P x) ∧ ∀ x y,⟪P x,y⟫_ℂ=⟪x,P y⟫_ℂ

theorem actual_stack_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H→L[ℂ]H) (hP : ‖P‖≤1) (hp : orthoProj P) (S : Set ℤ) :
    orthoProj (stackOp P hP S) := by
  refine ⟨stack_idempotent P hP hp.1 S,?_⟩
  intro v w
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  simp only [stackOp_apply]
  split_ifs <;> simp [hp.2]

def expPlanar {m : ℕ} (P : Plane m→L[ℂ]Plane m) : Prop :=
  ∃ a C : ℝ, 0<a ∧ 0≤C ∧
    ∀ x y v, ‖planarBlock P x y v‖≤C*Real.exp (-a*planeDist x (y.1,y.2))*‖v‖

def expStack {m : ℕ} (P : Layers (Plane m)→L[ℂ]Layers (Plane m)) : Prop :=
  ∃ a C : ℝ, 0<a ∧ 0≤C ∧
    ∀ j k x y v, ‖stackBlock P j k x y v‖≤C*Real.exp (-a*stackDist j x (k,(y.1,y.2)))*‖v‖

theorem actual_stack_exp {m : ℕ} (P : Plane m→L[ℂ]Plane m) (hP : ‖P‖≤1)
    (he : expPlanar P) (S : Set ℤ) : expStack (stackOp P hP S) := by
  obtain ⟨a,C,ha,hC,h⟩ := he
  exact ⟨a,C,ha,hC,actual_stack_exponential_blocks P hP hC h S⟩

def shiftConjugate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : Layers H→L[ℂ]Layers H) : Layers H→L[ℂ]Layers H :=
  shiftUp.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp shiftUp.symm.toLinearIsometry.toContinuousLinearMap)

theorem shiftConjugate_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : Layers H→L[ℂ]Layers H) (v : Layers H) :
    shiftConjugate T v = shiftUp (T (shiftUp.symm v)) := rfl

theorem shifted_nonnegative_stack {m : ℕ} (P : Plane m→L[ℂ]Plane m) (hP : ‖P‖≤1) :
    shiftConjugate (stackOp P hP (Set.Ici 0)) = stackOp P hP (Set.Ioi 0) := by
  apply ContinuousLinearMap.ext
  intro v
  exact shiftStack_eq_positive P hP v

/-- Generic projection K-zero rules for the actual ambient uniform Roe class.
Exponential kernel locality is the supplied generic sufficient membership
criterion; a unit translation is an ambient unitary. -/
structure AmbientRoeK0 (m : ℕ) (G : Type*) [AddCommGroup G] where
  classOf : (Layers (Plane m)→L[ℂ]Layers (Plane m))→G
  addOrthogonal : ∀ A B, expStack A → expStack B → orthoProj A → orthoProj B →
    (∀ v,A (B v)=0) → classOf (A+B)=classOf A+classOf B
  unitShiftInvariant : ∀ A, expStack A → orthoProj A →
    classOf (shiftConjugate A)=classOf A

/-- Named necessity direction of Bols Theorem 2.3, exact physical plane,
for the given value of the flux Chern index. Centres are real and
the uniform pointwise exponential definition is used. -/
def BolsNecessity {m : ℕ} (P : Plane m→L[ℂ]Plane m) (chern : ℤ) : Prop :=
  ∀ (ι : Type) (u : ι→Plane m), totalInProjection P u →
    pointwiseExp2 u → chern=0

theorem actual_single_plane_ambient_class_zero {m : ℕ} {G : Type*} [AddCommGroup G]
    (K : AmbientRoeK0 m G) (P : Plane m→L[ℂ]Plane m) (hP : ‖P‖≤1)
    (hp : orthoProj P) (he : expPlanar P) :
    K.classOf (stackOp P hP {0})=0 := by
  let B := stackOp P hP (Set.Ici 0)
  let V := stackOp P hP {0}
  have hB : expStack B := actual_stack_exp P hP he _
  have hV : expStack V := actual_stack_exp P hP he _
  have hProjB : orthoProj B := actual_stack_projection P hP hp _
  have hProjV : orthoProj V := actual_stack_projection P hP hp _
  have hC : expStack (shiftConjugate B) := by
    rw [show shiftConjugate B=stackOp P hP (Set.Ioi 0) from shifted_nonnegative_stack P hP]
    exact actual_stack_exp P hP he _
  have hC' : orthoProj (shiftConjugate B) := by
    rw [show shiftConjugate B=stackOp P hP (Set.Ioi 0) from shifted_nonnegative_stack P hP]
    exact actual_stack_projection P hP hp _
  have hsum : V+shiftConjugate B=B := by
    apply ContinuousLinearMap.ext
    intro v
    exact (actual_stack_shift_split P hP v).symm
  have h := K.addOrthogonal V (shiftConjugate B) hV hC hProjV hC'
    (actual_stack_shift_orthogonal P hP)
  rw [hsum,K.unitShiftInvariant B hB hProjB] at h
  have H : K.classOf V + K.classOf B = 0 + K.classOf B := by simpa using h.symm
  exact add_right_cancel H

/-- §8.3, actual one-plane vacuum counterexample. No positive lower occupancy. -/
theorem actual_wannier_vacuum_counterexample {m : ℕ} {G : Type*} [AddCommGroup G]
    (K : AmbientRoeK0 m G) (P : Plane m→L[ℂ]Plane m) (hP : ‖P‖≤1)
    (hp : orthoProj P) (he : expPlanar P) (chern : ℤ) (hc : chern≠0)
    (Bols : BolsNecessity P chern) :
    let V := stackOp P hP {0}
    orthoProj V ∧ expStack V ∧ K.classOf V=0 ∧
      (∀ v : Layers (Plane m),∀ j≠0,V v j=0) ∧
      (∀ ι : Type,¬∃ u : ι→Layers (Plane m),totalInProjection V u ∧ columnExp3 u) := by
  refine ⟨actual_stack_projection P hP hp _,actual_stack_exp P hP he _,
    actual_single_plane_ambient_class_zero K P hP hp he,?_,?_⟩
  · intro v j hj
    simp only [stackOp_apply,Set.mem_singleton_iff,if_neg hj]
  · rintro ι ⟨u,hu,hl⟩
    exact hc (Bols ι (fun i=>u i 0)
      (actual_ONB_restrict_layer_zero P hP u hu) (actual_projected_centres_localized hl))

#print axioms actual_wannier_vacuum_counterexample
end WannierVacuum
