import ZwartSchedule
import ZwartRewardFormula
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

variable {R : Type} {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]

theorem window_replay_in_band
    (r : ℝ) (hr : 0<r) (a b : ℝ) (mixed : ℕ→Bool) (pure : Bool)
    (agree : ∀ n : ℕ, a≤(n:ℝ)/r → (n:ℝ)/r≤b → mixed n=pure)
    (serve : Bool→R→List R→List R) (ins : Bool→R→List R→List R)
    (hlen : ∀ p x q, (ins p x q).length=q.length+1)
    (render : List (List R)→W) (lo hi : W→ℝ)
    (hRender : ∀ xs q, q∈xs → lo (render xs)≤(q.length:ℝ)/r ∧ (q.length:ℝ)/r≤hi (render xs))
    (F : W→ᵇ ℝ) (hF : ∀ x, lo x<a ∨ b<hi x → F x=0)
    (initial : List R) (marks : List (ZwartAnnular.Mark R)) :
    F (render (ZwartAnnular.trace (ZwartAnnular.step mixed serve ins) initial marks)) =
      F (render (ZwartAnnular.trace (ZwartAnnular.step (fun _=>pure) serve ins) initial marks)) := by
  let ok := fun q : List R=>decide (a≤(q.length:ℝ)/r ∧ (q.length:ℝ)/r≤b)
  let M := ZwartAnnular.step mixed serve ins
  let P := ZwartAnnular.step (fun _=>pure) serve ins
  have hf : ∀ q m, ok q = true → (ok (M q m)=ok (P q m)) ∧ (ok (M q m)=true → M q m=P q m) := by
    intro q m hq
    have hhq := of_decide_eq_true hq
    cases m with
    | tick t =>
      have he : M q (.tick t)=P q (.tick t) := by
        change serve (mixed q.length) t q=serve pure t q
        rw [agree q.length hhq.1 hhq.2]
      simp [he]
    | departure k =>
      have he : M q (.departure k)=P q (.departure k) := rfl
      simp [he]
    | arrival x =>
      have hlenM : (M q (.arrival x)).length=q.length+1 := hlen _ _ _
      have hlenP : (P q (.arrival x)).length=q.length+1 := hlen _ _ _
      refine ⟨by simp only [ok,hlenM,hlenP],?_⟩
      intro hm
      have hnew := of_decide_eq_true hm
      simp only [hlenM] at hnew
      change ins (mixed (q.length+1)) x q=ins pure x q
      rw [agree (q.length+1) (by exact_mod_cast hnew.1) (by exact_mod_cast hnew.2)]
  have hb : ∀ xs, (F ∘ render) xs ≠ 0 → ∀ q∈xs, ok q=true := by
    intro xs hxs q hq
    have hh := hRender xs q hq
    have hs : a≤lo (render xs) ∧ hi (render xs)≤b := by
      constructor
      · exact le_of_not_gt (fun h=>hxs (hF _ (Or.inl h)))
      · exact le_of_not_gt (fun h=>hxs (hF _ (Or.inr h)))
    exact decide_eq_true ⟨hs.1.trans hh.1,hh.2.trans hs.2⟩
  exact ZwartAnnular.observable_eq ok M P hf (F ∘ render) hb initial marks

structure PhysicalMarkedLaw (r : ℕ→ℝ) (W : Type*) where
  Inputs : ℕ→Type
  measurable : ∀ n, MeasurableSpace (Inputs n)
  κ : ∀ n, @Measure (Inputs n) (measurable n)
  prob_κ : ∀ n, @IsProbabilityMeasure _ (measurable n) (κ n)
  initial : ∀ n, Inputs n→List R
  events : ∀ n, Inputs n→List (ZwartAnnular.Mark R)
  serve : Bool→R→List R→List R
  insert : Bool→R→List R→List R
  insert_length : ∀ p x q, (insert p x q).length=q.length+1
  rendering : ∀ n, Inputs n→List (List R)→W

def stationary_window_expectation (r : ℕ→ℝ) (law : PhysicalMarkedLaw (R:=R) r W)
    (F : W→ᵇ ℝ) (p : ℕ→Bool) (n : ℕ) : ℝ :=
  letI := law.measurable n
  ∫ θ, F (law.rendering n θ (ZwartAnnular.trace (ZwartAnnular.step p law.serve law.insert)
    (law.initial n θ) (law.events n θ))) ∂law.κ n

theorem exact_mixed_stationary_agreement (r : ℕ→ℝ) (hr : Tendsto r atTop atTop)
    (law : PhysicalMarkedLaw (R:=R) r W)
    (lo hi : W→ℝ) (a b : ℝ) (ha : 0<a)
    (hRender : ∀ n θ xs q, q∈xs →
      lo (law.rendering n θ xs) ≤ (q.length:ℝ)/r n ∧ (q.length:ℝ)/r n ≤ hi (law.rendering n θ xs))
    (F : W→ᵇ ℝ) (hF : ∀ x, lo x<a ∨ b<hi x → F x=0) :
    ∀ᶠ j : ℕ in atTop,
      stationary_window_expectation r law F (oneFixedPolicy r hr) (subseq r hr j) =
        stationary_window_expectation r law F (fun _ => (j % 2 == 0)) (subseq r hr j) := by
  filter_upwards [fixed_policy_in_band r hr (b:=b) ha] with j hj
  unfold stationary_window_expectation
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  exact window_replay_in_band _ (scale_positive r hr j) a b _ _ hj law.serve law.insert law.insert_length
    (law.rendering _ θ) lo hi (hRender _ θ) F hF _ _
end
end ZwartFixed
