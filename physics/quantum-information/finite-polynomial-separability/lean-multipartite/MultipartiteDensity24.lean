import ThreeQubitStrictPPT24

namespace ChenDokovic
set_option maxHeartbeats 1800000
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A]

abbrev AncQubit24 (A : Type*) : Fin 3 ⊕ A → Type := Sum.elim (fun _ => Bool) (fun _ => Unit)
abbrev AncIndex24 (A : Type*) := (i : Fin 3 ⊕ A) → AncQubit24 A i

instance ancFintype24 (i : Fin 3 ⊕ A) : Fintype (AncQubit24 A i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr _ => inferInstanceAs (Fintype Unit)

instance ancNonempty24 (i : Fin 3 ⊕ A) : Nonempty (AncQubit24 A i) :=
  match i with
  | .inl _ => ⟨false⟩
  | .inr _ => ⟨()⟩

def ancEquiv24 : AncIndex24 A ≃ QPlane24 where
  toFun x i := x (Sum.inl i)
  invFun x i := match i with
    | .inl j => x j
    | .inr _ => ()
  left_inv x := by
    funext i
    cases i with
    | inl _ => rfl
    | inr _ => exact @Subsingleton.elim Unit _ _ _
  right_inv _ := rfl

def ancEmbed24 (M : Matrix QPlane24 QPlane24 ℂ) : Matrix (AncIndex24 A) (AncIndex24 A) ℂ :=
  M.submatrix ancEquiv24 ancEquiv24

def ancCompress24 (M : Matrix (AncIndex24 A) (AncIndex24 A) ℂ) : Matrix QPlane24 QPlane24 ℂ :=
  M.submatrix ancEquiv24.symm ancEquiv24.symm

theorem anc_tensor24 (u : (i : Fin 3 ⊕ A) → AncQubit24 A i → ℂ) (x : AncIndex24 A) :
    tensorCoordinates24 u x =
      tensorCoordinates24 (fun i b => u (Sum.inl i) b) (ancEquiv24 x) *
        (∏ a : A, u (Sum.inr a) ()) := by
  classical
  unfold tensorCoordinates24
  rw [Fintype.prod_sum_type]
  have hr : (∏ a : A, u (Sum.inr a) (x (Sum.inr a))) =
      ∏ a : A, u (Sum.inr a) () := by
    apply Finset.prod_congr rfl
    intro a _
    rw [show x (Sum.inr a) = () from @Subsingleton.elim Unit _ _ _]
  rw [hr]
  rfl

theorem ancEmbed_cone24 {M : Matrix QPlane24 QPlane24 ℂ}
    (h : M ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool)) :
    ancEmbed24 (A := A) M ∈ multiSeparableCone24 (AncQubit24 A) := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 _) at h
  induction h using AddSubmonoid.closure_induction with
  | mem N h =>
    obtain ⟨u,t,ht,rfl⟩ := h
    let v : (i : Fin 3 ⊕ A) → AncQubit24 A i → ℂ := fun i =>
      match i with
      | .inl j => u j
      | .inr _ => fun _ => 1
    apply AddSubmonoid.subset_closure
    refine ⟨v,t,ht,?_⟩
    ext x y
    change (t : ℂ) * (tensorCoordinates24 u (ancEquiv24 x) *
      star (tensorCoordinates24 u (ancEquiv24 y))) =
      (t : ℂ) * (tensorCoordinates24 v x * star (tensorCoordinates24 v y))
    rw [anc_tensor24, anc_tensor24]
    simp [v]
  | zero => exact (multiSeparableCone24 _).zero_mem
  | add M N _ _ hM hN => exact (multiSeparableCone24 _).add_mem hM hN

theorem ancCompress_cone24 {M : Matrix (AncIndex24 A) (AncIndex24 A) ℂ}
    (h : M ∈ multiSeparableCone24 (AncQubit24 A)) :
    ancCompress24 M ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 _) at h
  induction h using AddSubmonoid.closure_induction with
  | mem N h =>
    obtain ⟨u,t,ht,rfl⟩ := h
    let c := ∏ a : A, u (.inr a) ()
    let v : Fin 3 → Bool → ℂ := fun i => u (.inl i)
    apply AddSubmonoid.subset_closure
    refine ⟨v,t * Complex.normSq c,mul_nonneg ht (Complex.normSq_nonneg _),?_⟩
    ext x y
    change (t : ℂ) * (tensorCoordinates24 u (ancEquiv24.symm x) *
      star (tensorCoordinates24 u (ancEquiv24.symm y))) =
      ((t * Complex.normSq c : ℝ) : ℂ) *
        (tensorCoordinates24 v x * star (tensorCoordinates24 v y))
    rw [anc_tensor24, anc_tensor24, Complex.ofReal_mul, ← Complex.mul_conj]
    simp only [Equiv.apply_symm_apply, star_mul, Complex.star_def]
    ring
  | zero => exact (multiSeparableCone24 _).zero_mem
  | add M N _ _ hM hN => exact (multiSeparableCone24 _).add_mem hM hN

theorem ancEmbed_cone_iff24 (M : Matrix QPlane24 QPlane24 ℂ) :
    ancEmbed24 (A := A) M ∈ multiSeparableCone24 (AncQubit24 A) ↔
      M ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  refine ⟨fun h => ?_, ancEmbed_cone24⟩
  have h' := ancCompress_cone24 h
  have he : ancCompress24 (ancEmbed24 (A := A) M) = M := by
    ext x y
    simp [ancEmbed24, ancCompress24, Matrix.submatrix]
  rwa [he] at h'

noncomputable def ancPullback24
    (p : MvPolynomial (MultipartiteEntryIndex24 (AncIndex24 A)) ℝ) :
    MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ :=
  MvPolynomial.rename (fun p => (p.1, ancEquiv24 p.2.1, ancEquiv24 p.2.2)) p

theorem ancPullback_eval24 (M : Matrix QPlane24 QPlane24 ℂ)
    (p : MvPolynomial (MultipartiteEntryIndex24 (AncIndex24 A)) ℝ) :
    MvPolynomial.eval (multiEntryCoord24 M) (ancPullback24 p) =
      MvPolynomial.eval (multiEntryCoord24 (ancEmbed24 (A := A) M)) p := by
  rw [ancPullback24, MvPolynomial.eval_rename]
  rfl

section Density
open scoped Matrix ComplexOrder
variable {P : Type*} [Fintype P] {X Y : P → Type*}
  [∀ i, Nonempty (X i)] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem localEmbed_densityPSD24 (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ) (hM : M.PosSemidef) :
    (localEmbed24 e M).PosSemidef := by
  classical
  let E := localIndexMap24 e
  let V : Matrix ((i : P) → Y i) ((i : P) → X i) ℂ :=
    fun y x => if E x = y then 1 else 0
  have hVM (y : (i : P) → Y i) (j : (i : P) → X i) :
      (V * M) y j = if y ∈ Set.range E then M (Function.invFun E y) j else 0 := by
    rw [Matrix.mul_apply]
    by_cases hy : y ∈ Set.range E
    · obtain ⟨x,rfl⟩ := hy
      rw [if_pos ⟨x,rfl⟩, Function.leftInverse_invFun (localIndexMap24_injective e)]
      rw [Finset.sum_eq_single x]
      · simp [V]
      · intro z _ hz
        have hn : E z ≠ E x := fun h => hz ((localIndexMap24_injective e) h)
        simp [V, hn]
      · simp
    · rw [if_neg hy]
      apply Finset.sum_eq_zero
      intro z _
      have hn : E z ≠ y := fun h => hy ⟨z,h⟩
      simp [V, hn]
  have hconj (z : (i : P) → X i) (y : (i : P) → Y i) :
      Vᴴ z y = if E z = y then 1 else 0 := by
    by_cases h : E z = y <;> simp [Matrix.conjTranspose_apply,V,h]
  have heq : V * M * Vᴴ = localEmbed24 e M := by
    ext y z
    rw [Matrix.mul_apply]
    simp_rw [hVM, hconj]
    by_cases hy : y ∈ Set.range E
    · simp_rw [if_pos hy]
      by_cases hz : z ∈ Set.range E
      · obtain ⟨x,rfl⟩ := hz
        unfold localEmbed24
        rw [if_pos ⟨hy,show E x ∈ Set.range E from ⟨x,rfl⟩⟩]
        rw [Function.leftInverse_invFun (localIndexMap24_injective e)]
        rw [Finset.sum_eq_single x]
        · simp [E]
        · intro j _ hj
          have hn : E j ≠ E x := fun h => hj ((localIndexMap24_injective e) h)
          simp [hn]
        · simp
      · rw [show localEmbed24 e M y z = 0 by
          exact if_neg (fun h => hz h.2)]
        apply Finset.sum_eq_zero
        intro j _
        simp [show E j ≠ z from fun h => hz ⟨j,h⟩]
    · rw [show localEmbed24 e M y z = 0 by
        exact if_neg (fun h => hy h.1)]
      simp [hy]
  exact heq ▸ hM.mul_mul_conjTranspose_same V

noncomputable def zeroPadEntryPoly24 (e : (i : P) → X i ↪ Y i)
    (p : MultipartiteEntryIndex24 ((i : P) → Y i)) :
    MvPolynomial (MultipartiteEntryIndex24 ((i : P) → X i)) ℝ :=
  if p.2.1 ∈ Set.range (localIndexMap24 e) ∧ p.2.2 ∈ Set.range (localIndexMap24 e) then
    .X (p.1, Function.invFun (localIndexMap24 e) p.2.1, Function.invFun (localIndexMap24 e) p.2.2)
  else 0

theorem zeroPadEntryPoly_eval24 (e : (i : P) → X i ↪ Y i)
    (M : Matrix ((i : P) → X i) ((i : P) → X i) ℂ)
    (p : MultipartiteEntryIndex24 ((i : P) → Y i)) :
    MvPolynomial.eval (multiEntryCoord24 M) (zeroPadEntryPoly24 e p) =
      multiEntryCoord24 (localEmbed24 e M) p := by
  classical
  obtain ⟨b,x,y⟩ := p
  by_cases h : x ∈ Set.range (localIndexMap24 e) ∧ y ∈ Set.range (localIndexMap24 e)
  · cases b <;> simp [zeroPadEntryPoly24, multiEntryCoord24, localEmbed24, h]
  · cases b <;>
      simp only [zeroPadEntryPoly24, multiEntryCoord24, localEmbed24, if_neg h, map_zero,
        Complex.zero_im, Complex.zero_re, Bool.false_eq_true, if_false, if_true]

def HasFiniteMultipartiteDensityTests24 (Y : P → Type*) [∀ i,Fintype (Y i)] : Prop :=
  ∃ (k : ℕ) (ps : Fin k → MvPolynomial (MultipartiteEntryIndex24 ((i : P) → Y i)) ℝ),
    ∀ M : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ, M.PosSemidef → M.trace=1 →
      (M ∈ multiSeparableCone24 Y ↔ ∀ j, 0 ≤ MvPolynomial.eval (multiEntryCoord24 M) (ps j))

theorem finiteDensityTests_descend24 (e : (i : P) → X i ↪ Y i) :
    HasFiniteMultipartiteDensityTests24 Y → HasFiniteMultipartiteDensityTests24 X := by
  classical
  rintro ⟨k,ps,h⟩
  refine ⟨k,fun j => MvPolynomial.bind₁ (zeroPadEntryPoly24 e) (ps j),fun M hM ht => ?_⟩
  have hp (j : Fin k) : MvPolynomial.eval (multiEntryCoord24 M)
      (MvPolynomial.bind₁ (zeroPadEntryPoly24 e) (ps j)) =
      MvPolynomial.eval (multiEntryCoord24 (localEmbed24 e M)) (ps j) := by
    change MvPolynomial.aeval (multiEntryCoord24 M)
      (MvPolynomial.bind₁ (zeroPadEntryPoly24 e) (ps j)) =
      MvPolynomial.aeval (multiEntryCoord24 (localEmbed24 e M)) (ps j)
    rw [MvPolynomial.aeval_bind₁]
    exact congrArg (fun g => MvPolynomial.aeval g (ps j))
      (funext (zeroPadEntryPoly_eval24 e M))
  simp_rw [hp]
  have hcone : localEmbed24 e M ∈ multiSeparableCone24 Y ↔ M ∈ multiSeparableCone24 X :=
    ⟨fun h' => by simpa only [localCompress_embed24 e M] using localCompress_cone24 e h',
     localEmbed_cone24 e⟩
  exact hcone.symm.trans (h _ (localEmbed_densityPSD24 e M hM)
    ((localEmbed24_trace e M).trans ht))

theorem noFiniteDensityConjunction_ofThreeParties24
    (Y : Fin 3 ⊕ A → Type*) [∀ i, Fintype (Y i)]
    (e : (i : Fin 3) → Bool ↪ Y (Sum.inl i))
    (w : (a : A) → Y (Sum.inr a)) :
    ¬ HasFiniteMultipartiteDensityTests24 Y := by
  classical
  let f : (i : Fin 3 ⊕ A) → AncQubit24 A i ↪ Y i := fun i =>
    match i with
    | .inl j => e j
    | .inr a => ⟨fun _ => w a, fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩
  intro h
  obtain ⟨k,ps,hs⟩ := finiteDensityTests_descend24 f h
  apply noFiniteWeakPolynomialConjunction_threeQubitPD24
  refine ⟨k,fun j => ancPullback24 (ps j),fun M ht hM => ?_⟩
  simp_rw [ancPullback_eval24]
  have hm : (ancEmbed24 (A := A) M).PosSemidef := hM.posSemidef.submatrix ancEquiv24
  have audit (J : Fintype (AncIndex24 A)) :
      @Matrix.trace (AncIndex24 A) ℂ J _ (ancEmbed24 (A := A) M) = 1 := by
    letI : Fintype (AncIndex24 A) := J
    change (∑ x : AncIndex24 A, M (ancEquiv24 x) (ancEquiv24 x)) = 1
    exact (Equiv.sum_comp ancEquiv24 (fun i => M i i)).trans ht
  refine (ancEmbed_cone_iff24 (A := A) M).symm.trans
    (hs (ancEmbed24 (A := A) M) ?_ (audit _))
  convert hm using 1 <;> apply Subsingleton.elim

section Relabel
variable {Q : Type*} [Fintype Q]

theorem reindexCone24 (Y : P → Type*) (e : Q ≃ P)
    {M : Matrix ((i : P) → Y i) ((i : P) → Y i) ℂ}
    (h : M ∈ multiSeparableCone24 Y) :
    M.submatrix (Equiv.piCongrLeft Y e) (Equiv.piCongrLeft Y e) ∈
      multiSeparableCone24 (fun i => Y (e i)) := by
  classical
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 _) at h
  induction h using AddSubmonoid.closure_induction with
  | mem N h =>
    obtain ⟨u,t,ht,rfl⟩ := h
    apply AddSubmonoid.subset_closure
    refine ⟨fun i => u (e i),t,ht,?_⟩
    ext x y
    have hprod (z : (i : Q) → Y (e i)) :
        tensorCoordinates24 u (Equiv.piCongrLeft Y e z) =
          tensorCoordinates24 (fun i => u (e i)) z := by
      unfold tensorCoordinates24
      rw [← Equiv.prod_comp e (fun j => u j ((Equiv.piCongrLeft Y e z) j))]
      simp
    change (t : ℂ) * (tensorCoordinates24 u (Equiv.piCongrLeft Y e x) *
      star (tensorCoordinates24 u (Equiv.piCongrLeft Y e y))) = _
    rw [hprod, hprod]
    rfl
  | zero => exact (multiSeparableCone24 _).zero_mem
  | add M N _ _ hM hN => exact (multiSeparableCone24 _).add_mem hM hN

theorem unReindexCone24 (Y : P → Type*) (e : Q ≃ P)
    {M : Matrix ((i : Q) → Y (e i)) ((i : Q) → Y (e i)) ℂ}
    (h : M ∈ multiSeparableCone24 (fun i => Y (e i))) :
    M.submatrix (Equiv.piCongrLeft Y e).symm (Equiv.piCongrLeft Y e).symm ∈
      multiSeparableCone24 Y := by
  classical
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 _) at h
  induction h using AddSubmonoid.closure_induction with
  | mem N h =>
    obtain ⟨u,t,ht,rfl⟩ := h
    let v := Equiv.piCongrLeft (fun i => Y i → ℂ) e u
    apply AddSubmonoid.subset_closure
    refine ⟨v,t,ht,?_⟩
    ext x y
    have hprod (z : (i : P) → Y i) :
        tensorCoordinates24 v z =
          tensorCoordinates24 u ((Equiv.piCongrLeft Y e).symm z) := by
      unfold tensorCoordinates24
      rw [← Equiv.prod_comp e (fun j => v j (z j))]
      simp [v]
    change (t : ℂ) * (tensorCoordinates24 u ((Equiv.piCongrLeft Y e).symm x) *
      star (tensorCoordinates24 u ((Equiv.piCongrLeft Y e).symm y))) =
      (t : ℂ) * (tensorCoordinates24 v x * star (tensorCoordinates24 v y))
    rw [hprod,hprod]
  | zero => exact (multiSeparableCone24 _).zero_mem
  | add M N _ _ hM hN => exact (multiSeparableCone24 _).add_mem hM hN

theorem densityTests_reindex24 (Y : P → Type*) [∀ i, Fintype (Y i)] (e : Q ≃ P) :
    HasFiniteMultipartiteDensityTests24 Y →
      HasFiniteMultipartiteDensityTests24 (fun i => Y (e i)) := by
  classical
  rintro ⟨k,ps,h⟩
  let d := Equiv.piCongrLeft Y e
  let mapCoord : MultipartiteEntryIndex24 ((i : P) → Y i) →
      MultipartiteEntryIndex24 ((i : Q) → Y (e i)) :=
    fun p => (p.1,d.symm p.2.1,d.symm p.2.2)
  refine ⟨k, fun j => MvPolynomial.rename mapCoord (ps j), fun M hM ht => ?_⟩
  let N := M.submatrix d.symm d.symm
  have hn : N.PosSemidef := hM.submatrix _
  have htr : N.trace = 1 := by
    change (∑ i, M (d.symm i) (d.symm i)) = 1
    exact (Equiv.sum_comp d.symm (fun i => M i i)).trans ht
  have hcone : N ∈ multiSeparableCone24 Y ↔ M ∈ multiSeparableCone24 (fun i => Y (e i)) := by
    refine ⟨fun hc => ?_, unReindexCone24 Y e⟩
    have hh := reindexCone24 Y e hc
    have he : N.submatrix d d = M := by
      ext x y
      simp [N,Matrix.submatrix]
    rwa [he] at hh
  simp_rw [MvPolynomial.eval_rename]
  exact hcone.symm.trans (h N hn htr)

end Relabel

/-- The density-matrix obstruction for any finite family having three distinct
nontrivial parties, with no restriction on the other positive dimensions. -/
theorem noFiniteDensityConjunction_ofThreeNontrivial24
    (Y : P → Type*) [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    (j : Fin 3 ↪ P) (e : (i : Fin 3) → Bool ↪ Y (j i)) :
    ¬ HasFiniteMultipartiteDensityTests24 Y := by
  classical
  let A := {p : P // p ∉ Set.range j}
  let d : Fin 3 ⊕ A ≃ P :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl A)).trans
      (Equiv.Set.sumCompl (Set.range j))
  have hd (i : Fin 3) : d (.inl i) = j i := rfl
  intro h
  apply noFiniteDensityConjunction_ofThreeParties24 (A := A) (fun i => Y (d i))
    (fun i => by change Bool ↪ Y (d (.inl i)); rw [hd]; exact e i) (fun a => Classical.choice (inferInstance : Nonempty (Y (d (.inr a)))))
  exact densityTests_reindex24 Y d h

#print axioms noFiniteDensityConjunction_ofThreeNontrivial24


end Density
#print axioms noFiniteDensityConjunction_ofThreeParties24

end ChenDokovic
