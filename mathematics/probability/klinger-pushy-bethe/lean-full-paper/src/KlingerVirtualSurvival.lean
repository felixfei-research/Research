import KlingerVirtualForest

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
namespace PushyBethe
variable {b k : ℕ}

theorem abstractOpen_depth (D : ℕ) (ω : Address→Bool) (a : Address)
    (h : abstractOpen D ω a) : treeDepth D a.length ω := by
  induction a generalizing ω with
  | nil => exact h.2 0 le_rfl
  | cons j a ih =>
    have hj : j<D := h.1 j (by simp)
    have ha : abstractOpen D (childField ω j) a := by
      refine ⟨fun i hi=>h.1 i (List.mem_cons_of_mem _ hi),?_⟩
      intro i hi
      exact h.2 (i+1) (by simp; omega)
    exact ⟨h.2 0 (by simp),⟨j,hj⟩,ih _ ha⟩

theorem virtual_survives_if_infinite (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (h : ¬(actualWalkable hb r.toPolicy (virtualPhysicalField hb r η)).Finite) :
    ∃ i<VacancyMachine.initialCount b k,treeSurvives (b^(k+1)) (virtualRootField η i) := by
  classical
  by_contra! hn
  let C := VacancyMachine.initialCount b k
  let D := b^(k+1)
  have hbad (i : Fin C) : ∃ n,¬treeDepth D n (virtualRootField η i.val) := by
    exact not_forall.mp (hn i.val i.isLt)
  let f (i : Fin C) := Classical.choose (hbad i)
  let N := Finset.univ.sup f
  have hAct (n : ℕ) : activeAt hb r (virtualPhysicalField hb r η) n := by
    by_contra hN
    exact h (by rw [actualWalkable_finite_on_stop hb r.toPolicy _ n (Finset.not_nonempty_iff_eq_empty.mp hN)]; exact Finset.finite_toSet _)
  let g (n : ℕ) := virtualTokenLabel (⟨n,hAct n⟩:VirtualToken hb r η)
  have hg : Function.Injective g := fun n m h=>congrArg Subtype.val (virtualTokenLabel_injective hb r η h)
  have hbound (n : ℕ) : g n∈descBall (max C D) [] (N+1) := by
    obtain ⟨i,hi,a,he,ha⟩:=virtualToken_label_open hb r η (⟨n,hAct n⟩:VirtualToken hb r η)
    have hlen : a.length<N := by
      by_contra! hn
      let j : Fin C:=⟨i,hi⟩
      have hf : f j≤N:=Finset.le_sup (f:=f) (Finset.mem_univ j)
      exact Classical.choose_spec (hbad j) (treeDepth_anti D (hf.trans hn) _ (abstractOpen_depth D _ a ha))
    refine descBall_mem.mpr ⟨i::a,by simp; omega,?_,by simpa [g] using he⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi.trans_le (le_max_left _ _)
    · exact (ha.1 j hj).trans_le (le_max_right _ _)
  let g' (n : ℕ) : {x // x∈descBall (max C D) [] (N+1)} := ⟨g n,hbound n⟩
  letI : Finite ℕ := Finite.of_injective g' (fun n m h=>hg (congrArg Subtype.val h))
  exact (inferInstance : Infinite ℕ).false

theorem virtualRootField_law (i : ℕ) (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw (Address ⊕ ℕ) p hp).map (fun η=>virtualRootField η i)=siteVacancyLaw Address p hp :=
  siteLaw_restrict_injection (fun a=>Sum.inl (i::a)) (by intro a b h; simpa using Sum.inl.inj h) p hp

theorem virtualRoot_thinningPositive_ae (hb : 2≤b) (p q : ℝ≥0) (hp : p≤1) (hq : q≤1)
    (hq0 : 0<q) (hs : 1<((b^(k+1):ℕ):ℝ)*(p*q:ℝ≥0)) :
    ∀ᵐ η ∂siteVacancyLaw (Address ⊕ ℕ) p hp, ∀ i : ℕ,
      treeSurvives (b^(k+1)) (virtualRootField η i)→
       0<thinningMass (b^(k+1)) q hq (virtualRootField η i) := by
  have hD : 2≤b^(k+1) := hb.trans (Nat.le_pow (by omega))
  rw [ae_all_iff]
  intro i
  have hf : Measurable (fun η=>virtualRootField η i) := by unfold virtualRootField; fun_prop
  have h := thinningPositive_ae_on_survival _ hD p q hp hq hq0 hs
  rw [←virtualRootField_law i p hp] at h
  exact ae_of_ae_map hf.aemeasurable h

#print axioms virtual_survives_if_infinite
#print axioms virtualRoot_thinningPositive_ae
end PushyBethe
