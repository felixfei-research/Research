import FA1FFiniteGross
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def flatWeight (q : ℝ) (w : ℕ) : (Fin w→Bool)→ℝ :=
  conditionedBernWeight q flatNonempty

/-- Blondel–Cancrini–Martinelli–Roberto–Toninelli Thm. 6.1, specialized
to a path with filled exterior, conditioned to have a vacancy. -/
def NamedFlatBlockGap (q : ℝ) : Prop :=
  ∃ γ : ℝ, 0<γ ∧ ∀ (w : ℕ), 1<w → ∀ f : (Fin w→Bool)→ℝ,
    γ*finVar (flatWeight q w) f ≤ gatedDirichlet q flatNonempty flatEnabled f

/-- Generic finite probability entropy/variance comparison (Diaconis–
Saloff-Coste, Appendix, convenient larger constant). The lower mass
bound is only on the nonzero support. -/
def NamedFiniteEntropyVariance : Prop :=
  ∀ (X : Type) [Fintype X], ∀ (π : X→ℝ) (h : ℝ), 0≤h →
    (∀ x,0≤π x) → (∑ x,π x)=1 → (∀ x, 0<π x → Real.exp (-h)≤π x) →
    ∀ f : X→ℝ, finEntropy π (fun x=>(f x)^2) ≤ (4+2*h)*finVar π f

/-- Finite independent product tensorization, in the variance and
entropy section forms of Faris–Segal (Chen–Liu–Saloff-Coste Thm. 1.3).
Both inequalities are on an actual normalized product mass. -/
def NamedFiniteTensorization : Prop :=
  ∀ (X : Type) [Fintype X], ∀ (k : ℕ) (π : X→ℝ),
    (∀ z,0≤π z) → (∑ z,π z)=1 →
    ∀ F : (Fin k→X)→ℝ,
      (finVar (fun z=>∏ i,π (z i)) F ≤
        ∑ z, (∏ i,π (z i))*∑ b,finVar π (fun w=>F (Function.update z b w))) ∧
      (finEntropy (fun z=>∏ i,π (z i)) (fun z=>(F z)^2) ≤
        ∑ z, (∏ i,π (z i))*∑ b,finEntropy π (fun w=>(F (Function.update z b w))^2))

/-- The two general finite spectral/Gross consequences, with the exact
Dirichlet-rate representation and detailed balance supplied separately.
The output is L² and Lᵖ norms; no pointwise or TV rate is assumed. -/
def NamedFiniteSpectralGross : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V],
    ∀ (q : ℝ), 0<q → q<1 → ∀ (S : (V→Bool)→Prop) (G : V→(V→Bool)→Prop)
    (U : ProposalRule V (V→Bool)),
    (∃ x,S x) →
    (∀ x (i : V) b,S x→S (U i b x)) →
    (∀ (i : V) x,
      conditionedBernWeight q S x*allowedFlipRate q S G i x =
        conditionedBernWeight q S (toggle i x)*allowedFlipRate q S G i (toggle i x)) →
    (∀ f x, proposalGeneratorMap q U f x =
      ∑ i, allowedFlipRate q S G i x*(f (toggle i x)-f x)) →
    ∀ (γ α : ℝ), 0<γ → 0<α →
      (∀ f,γ*finVar (conditionedBernWeight q S) f ≤ gatedDirichlet q S G f) →
      (∀ f,finEntropy (conditionedBernWeight q S) (fun x=>(f x)^2) ≤ α*gatedDirichlet q S G f) →
      (∀ t≥0,∀ f : (V→Bool)→ℝ,
        finAbsMoment (conditionedBernWeight q S) 2
          (proposalP q t U (fun y=>f y-finMean (conditionedBernWeight q S) f)) ≤
            (Real.exp (-γ*t))^2*finVar (conditionedBernWeight q S) f) ∧
      (∀ s≥0,∀ f : (V→Bool)→ℝ,
        finAbsMoment (conditionedBernWeight q S) (1+Real.exp (4*s/α)) (proposalP q s U f) ≤
          (finAbsMoment (conditionedBernWeight q S) 2 f)^((1+Real.exp (4*s/α))/2))

private lemma bern_nonnegative {V : Type} [Fintype V] {q : ℝ} (hq : 0≤q) (hQ : q≤1) (x : V→Bool) :
    0≤bernWeight q x := Finset.prod_nonneg (fun i _=>spinWeight_nonneg hq hQ (x i))

lemma conditioned_nonnegative {V : Type} [Fintype V] [DecidableEq V] {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (S : (V→Bool)→Prop) (x : V→Bool) : 0≤conditionedBernWeight q S x := by
  by_cases h : S x
  · rw [conditionedBernWeight,if_pos h]
    exact div_nonneg (bern_nonnegative hq hQ x) (Finset.sum_nonneg (fun y _=>by
      by_cases hy : S y <;> simp [hy,bern_nonnegative hq hQ]))
  · simp [conditionedBernWeight,h]

lemma conditioned_min_mass {V : Type} [Fintype V] [DecidableEq V] {q : ℝ} (hq : 0<q) (hQ : q<1)
    (S : (V→Bool)→Prop) (x : V→Bool) (hx : S x) :
    Real.exp (-(Fintype.card V:ℝ)*(-Real.log (min q (1-q)))) ≤ conditionedBernWeight q S x := by
  let a := min q (1-q)
  have ha : 0<a := lt_min hq (by linarith)
  have A : a^(Fintype.card V)≤bernWeight q x := by
    have H := Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : V=>a)
      (g:=fun i=>spinWeight q (x i)) (fun _ _=>ha.le) (fun i _=>by
       cases h : x i <;> simp [spinWeight,h,a])
    simpa only [Finset.prod_const,Finset.card_univ,bernWeight] using H
  let Z := ∑ y, if S y then bernWeight q y else 0
  have HZ : Z≤1 := by
    have W := Finset.sum_le_sum (s:=Finset.univ) (fun y _=>show
      (if S y then bernWeight q y else 0)≤bernWeight q y by
      by_cases hy : S y <;> simp [hy,bern_nonnegative hq.le hQ.le])
    rwa [bernWeight_normalized] at W
  have pZ : 0<Z := by
    have H : ∀ y : V→Bool,0≤(if S y then bernWeight q y else 0) := by
      intro y; by_cases hy : S y <;> simp [hy,bern_nonnegative hq.le hQ.le]
    have W := Finset.single_le_sum (f:=fun y=>if S y then bernWeight q y else 0)
      (fun y _=>H y) (Finset.mem_univ x)
    exact (show 0<(if S x then bernWeight q x else 0) by simp [hx,bernWeight_pos hq hQ]).trans_le W
  have E : Real.exp (-(Fintype.card V:ℝ)*(-Real.log a))=a^(Fintype.card V) := by
    rw [neg_mul_neg,Real.exp_nat_mul,Real.exp_log ha]
  rw [E,conditionedBernWeight,if_pos hx]
  exact A.trans ((le_div_iff₀ pZ).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left HZ (bern_nonnegative hq.le hQ.le x)))

theorem block_uniform_entropy_from_min_and_gap {q : ℝ} (hq : 0<q) (hQ : q<1)
    (compar : NamedFiniteEntropyVariance) {γ : ℝ} (hγ : 0<γ)
    (gap : ∀ (w : ℕ), 1<w → ∀ f : (Fin w→Bool)→ℝ,
      γ*finVar (flatWeight q w) f≤gatedDirichlet q flatNonempty flatEnabled f)
    {w : ℕ} (hw : 1<w) (f : (Fin w→Bool)→ℝ) :
    finEntropy (flatWeight q w) (fun x=>(f x)^2) ≤
      ((4+2*((w:ℝ)*(-Real.log (min q (1-q)))))/γ)*gatedDirichlet q flatNonempty flatEnabled f := by
  let π := flatWeight q w
  let h := (w:ℝ)*(-Real.log (min q (1-q)))
  have H : ∃ x : Fin w→Bool,flatNonempty x :=
    ⟨fun _=>true,⟨⟨0,by omega⟩,rfl⟩⟩
  have Hh : 0≤h := mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr
    (Real.log_nonpos (lt_min hq (by linarith)).le ((min_le_left _ _).trans hQ.le)))
  have M (x : Fin w→Bool) (hx : 0<π x) : Real.exp (-h)≤π x := by
    have S : flatNonempty x := by
      by_contra N; exact (lt_irrefl (0:ℝ)) (by simpa [π,flatWeight,conditionedBernWeight,N] using hx)
    simpa [h,flatWeight,π] using conditioned_min_mass hq hQ flatNonempty x S
  have T := compar (Fin w→Bool) π h Hh (conditioned_nonnegative hq.le hQ.le flatNonempty)
    (conditionedBernWeight_normalized hq hQ flatNonempty H) M f
  apply T.trans
  have G := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using gap w hw f)
  exact (mul_le_mul_of_nonneg_left G (show 0≤4+2*h by positivity)).trans_eq (by dsimp [π,h]; ring)

#print axioms block_uniform_entropy_from_min_and_gap
end FA1FLine
