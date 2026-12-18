import WilsonEdgeDerivative
import WilsonGauge

noncomputable section
namespace WilsonUpper
open WilsonTorus
open scoped BigOperators

def gaugeEdges {n : ℕ} {A : Type*} [AddCommGroup A] (φ : Vertex n → A) : Edge n → A
  | (false,(x,y)) => φ (succFin x,y) - φ (x,y)
  | (true,(x,y)) => φ (x,succFin y) - φ (x,y)

theorem actual_edgeGauge_kernel {n : ℕ} {A : Type*} [AddCommGroup A]
    (a : Edge n → A) (h : edgeQuotient a = 0) : ∃ φ, a = gaugeEdges φ := by
  have H (p : independentPlaquette n) : edgeCurl a p.val = 0 :=
    congrFun h (.inl p)
  have C (p : Vertex n) : edgeCurl a p = 0 := by
    by_cases E : p = (0,0)
    · subst p
      rw [omitted_edgeCurl]
      simp [h]
    · exact H ⟨p,E⟩
  have hH : edgePeriod a false = 0 := congrFun h (.inr false)
  have hV : edgePeriod a true = 0 := congrFun h (.inr true)
  obtain ⟨φ,hφ⟩ := (finite_flat_zero_period_gauge (Nat.succ_pos n) (horizontal a)
    (vertical a)).mp ⟨fun x y => C (x,y), (periodH_extend _).trans hH,
      (periodV_extend _).trans hV⟩
  refine ⟨fun p => φ p.1 p.2, ?_⟩
  funext e
  rcases e with ⟨b,x,y⟩
  cases b
  · exact (hφ x y).1
  · exact (hφ x y).2

def GaugeInvariant {n : ℕ} {A : Type*} [AddCommGroup A] (f : (Edge n → A) → ℝ) :=
  ∀ a φ, f (a + gaugeEdges φ) = f a

theorem actual_edgeGauge_fiber {n : ℕ} {A : Type*} [AddCommGroup A]
    {f : (Edge n → A) → ℝ} (hf : GaugeInvariant f) {a b : Edge n → A}
    (h : edgeQuotient a = edgeQuotient b) : f a = f b := by
  have hb : edgeQuotient (a-b) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨φ,H⟩ := actual_edgeGauge_kernel _ hb
  have hh : a = b + gaugeEdges φ := by rw [← H,add_comm,sub_add_cancel]
  calc
    f a = f (b + gaugeEdges φ) := congrArg f hh
    _ = f b := hf b φ

#print axioms actual_edgeGauge_fiber
end WilsonUpper
end
noncomputable section
namespace WilsonUpper
open scoped BigOperators

def circleEdges {n : ℕ} (a : Edge n → ℝ) (i : Edge n) : CircleAngle :=
  (a i : CircleAngle)

theorem circleEdges_surjective (n : ℕ) : Function.Surjective (circleEdges (n := n)) := by
  intro a
  choose x hx using fun i => QuotientAddGroup.mk_surjective (a i)
  exact ⟨x,funext hx⟩

theorem circleEdges_cont (n : ℕ) : Continuous (circleEdges (n := n)) := by
  apply continuous_pi
  intro j
  exact (show Continuous ((↑) : ℝ → CircleAngle) from continuous_quotient_mk').comp
    (continuous_apply j)

theorem circleEdges_add {n : ℕ} (a b : Edge n → ℝ) :
    circleEdges (a+b) = circleEdges a + circleEdges b := rfl

def circleCoords {n : ℕ} (q : QuotientCoordinate n → ℝ) (i : QuotientCoordinate n) :
    CircleAngle := q i

theorem circleEdges_commutes {n : ℕ} (a : Edge n → ℝ) :
    edgeQuotient (circleEdges a) = circleCoords (linearEdgeQuotient n a) := by
  funext i
  cases i with
  | inl p => rfl
  | inr b =>
    let m : ℝ →+ CircleAngle := QuotientAddGroup.mk' _
    cases b
    · exact (map_sum m (fun x : Fin (n+1) => horizontal a x 0) Finset.univ).symm
    · exact (map_sum m (fun y : Fin (n+1) => vertical a 0 y) Finset.univ).symm

theorem compact_fiber_descend {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] {g : X → Y}
    (hg : Continuous g) (hs : Function.Surjective g) {f : X → Z} (hf : Continuous f)
    (hF : ∀ ⦃x y⦄, g x = g y → f x = f y) :
    ∃ F : Y → Z, Continuous F ∧ ∀ x, F (g x) = f x := by
  let F := fun y => f (Classical.choose (hs y))
  have H (x : X) : F (g x) = f x := hF (Classical.choose_spec (hs (g x)))
  refine ⟨F, (IsQuotientMap.of_surjective_continuous hs hg).continuous_iff.mpr ?_, H⟩
  rwa [show F ∘ g = f from funext H]

def edgeFn {n : ℕ} (f : (Edge n → CircleAngle) → ℝ) := f ∘ circleEdges

theorem edge_deriv_fiber {n : ℕ} {f : (Edge n → CircleAngle) → ℝ}
    {a b : Edge n → ℝ} {Da Db : (Edge n → ℝ) →L[ℝ] ℝ} (hf : GaugeInvariant f)
    (ha : HasFDerivAt (edgeFn f) Da a) (hb : HasFDerivAt (edgeFn f) Db b)
    (h : edgeQuotient (circleEdges a) = edgeQuotient (circleEdges b)) :
    Da = Db := by
  have H (v : Edge n → ℝ) : edgeFn f (v+a) = edgeFn f (v+b) :=
    actual_edgeGauge_fiber hf (by rw [circleEdges_add,circleEdges_add,map_add,map_add,h])
  have H₁ : HasFDerivAt (fun v => edgeFn f (v+a)) Da 0 := by
    have A : HasFDerivAt (edgeFn f) Da ((fun v => v+a) 0) := by simpa using ha
    simpa using A.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : Edge n → ℝ)).add_const a)
  have H₂ : HasFDerivAt (fun v => edgeFn f (v+b)) Db 0 := by
    have B : HasFDerivAt (edgeFn f) Db ((fun v => v+b) 0) := by simpa using hb
    simpa using B.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : Edge n → ℝ)).add_const b)
  rw [funext H] at H₁
  exact H₁.unique H₂

#print axioms edge_deriv_fiber
end WilsonUpper
end
