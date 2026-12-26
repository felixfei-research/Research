import KleinGordonUniformRayIteration

open scoped ENNReal NNReal
open MeasureTheory Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- Coherent finite-step solutions form a global real-ray solution for every
finite parameter value. The global field need not be integrable on the
whole half-line; each causal convolution value uses only its finite past,
and the proven support locality transfers the equation exactly. -/
theorem actual_global_real_ray_of_seed (c : ℕ→ℂ) (p : ℂ) (hp : p.im≠0)
    (a0 : ℝ) (ha0 : 0<a0) (seed : ℝ→Wiener) (hseed : RayState c p a0 seed)
    (L : ℝ) (hL : 1≤L) (hseedL : ∀ t∈Icc 0 L, ‖seed t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (hodd : ∀ n, ¬Odd (n+3)→c n=0) :
    ∃ f : ℝ→Wiener, Causal f ∧ RayOdd f ∧ AgreeThrough f seed a0 ∧
      ContinuousOn f (Ici 0) ∧
      (∀ t : ℝ,0≤t→Summable (fun n=>‖c n • rayFold f (n+3) t‖)) ∧
      ∀ t : ℝ,0≤t→∀ n : ℤ,((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=rayNonlinear c f t n := by
  classical
  obtain ⟨δ,hδ,hstep⟩ := actual_uniform_ray_step c p hp a0 ha0 seed hseed L hL hseedL hcoef hodd
  let r : ℕ→ℝ := fun n=>a0+(n:ℝ)*δ
  have hr0 : r 0=a0 := by simp [r]
  have hr : ∀ n,a0≤r n := by intro n;dsimp [r];exact le_add_of_nonneg_right (by positivity)
  have hrpos : ∀ n,0<r n := fun n=>ha0.trans_le (hr n)
  have hrs : ∀ n,r (n+1)=r n+δ := by intro n;dsimp [r];push_cast;ring
  have hmono : Monotone r := by
    intro m n h
    dsimp [r]
    gcongr
  let S : ℕ→Type := fun n=>{g : ℝ→Wiener // RayState c p (r n) g ∧ AgreeThrough g seed a0}
  have init : S 0 := ⟨seed,by rw [hr0];exact hseed,fun _ _=>rfl⟩
  have next : ∀ n (s : S n), ∃ y : S (n+1), AgreeThrough y.1 s.1 (r n) := by
    intro n s
    obtain ⟨f,hf,he⟩ := hstep (r n) (hr n) s.1 s.2.1 s.2.2
    have hh : RayState c p (r (n+1)) f := by rwa [hrs n]
    have hseed' : AgreeThrough f seed a0 := fun t ht=>(he t (ht.trans (hr n))).trans (s.2.2 t ht)
    exact ⟨⟨f,hh,hseed'⟩,he⟩
  let seq : ∀ n,S n := Nat.rec init (fun n s=>Classical.choose (next n s))
  have hsucc : ∀ n,AgreeThrough (seq (n+1)).1 (seq n).1 (r n) := by
    intro n
    exact Classical.choose_spec (next n (seq n))
  have hcoh : ∀ m n,m≤n→AgreeThrough (seq n).1 (seq m).1 (r m) := by
    intro m n h
    induction n,h using Nat.le_induction with
    | base => intro t ht;rfl
    | succ n h ih =>
      intro t ht
      exact (hsucc n t (ht.trans (hmono h))).trans (ih t ht)
  have hcover : ∀ t : ℝ,∃ n : ℕ,t≤r n := by
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt ((t-a0)/δ)
    refine ⟨n,?_⟩
    have hz := (div_lt_iff₀ hδ).1 hn
    dsimp [r]
    linarith
  let idx : ℝ→ℕ := fun t=>Classical.choose (hcover t)
  let f : ℝ→Wiener := fun t=>(seq (idx t)).1 t
  have hmatch : ∀ n,AgreeThrough f (seq n).1 (r n) := by
    intro n t ht
    have hi : t≤r (idx t) := Classical.choose_spec (hcover t)
    change (seq (idx t)).1 t=(seq n).1 t
    rcases le_total n (idx t) with h|h
    · exact hcoh n (idx t) h t ht
    · exact (hcoh (idx t) n h t hi).symm
  have hfC : Causal f := by intro t ht;exact (seq (idx t)).2.1.causal t ht
  have hfO : RayOdd f := by intro t;exact (seq (idx t)).2.1.odd t
  have hfSeed : AgreeThrough f seed a0 := by
    intro t ht
    exact (hmatch 0 t (by rwa [hr0])).trans ((seq 0).2.2 t ht)
  have hfcont : ContinuousOn f (Ici 0) := by
    intro t ht
    obtain ⟨n,hn⟩ := hcover (t+1)
    have htn : t<r n := by linarith
    have hen : f=ᶠ[nhdsWithin t (Ici 0)] (seq n).1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (show t∈Iio (r n) from htn))] with s hs
      exact hmatch n s (le_of_lt hs)
    apply ContinuousWithinAt.congr_of_eventuallyEq_of_mem _ hen ht
    have hloc : ContinuousWithinAt (seq n).1 (Icc 0 (r n)) t := (seq n).2.1.continuous t ⟨ht,htn.le⟩
    apply hloc.mono_of_mem_nhdsWithin
    have hb : Iio (r n)∈nhds t := isOpen_Iio.mem_nhds htn
    exact mem_of_superset (inter_mem (self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds hb)) (by intro s hs; exact ⟨hs.1,hs.2.le⟩)
  have hsums : ∀ t : ℝ,0≤t→Summable (fun n=>‖c n • rayFold f (n+3) t‖) := by
    intro t ht
    let m := idx t
    have htM : t≤r m := Classical.choose_spec (hcover t)
    let g := (seq m).1
    obtain ⟨hi,B,hB,hb⟩ := (seq m).2.1.bounded
    let Q := max L (max B t)
    have hQ : 1≤Q := hL.trans (le_max_left _ _)
    have hBQ : B≤Q := (le_max_left _ _).trans (le_max_right _ _)
    have htQ : t≤Q := (le_max_right _ _).trans (le_max_right _ _)
    have hLQ : L≤Q := le_max_left _ _
    have hcoefQ : ∀ n,‖c n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
    apply (rayEnvelope_summable Q).of_nonneg_of_le (fun _=>norm_nonneg _)
    intro n
    rw [rayFold_agreeThrough f g (r m) hfC (seq m).2.1.causal (hmatch m) _ t htM]
    exact rayNonlinear_term_bound g ⟨hi,B,hB,hb⟩ (seq m).2.1.causal c Q hQ (fun s _=>(hb s).trans hBQ) hcoefQ t ⟨ht,htQ⟩ n
  refine ⟨f,hfC,hfO,hfSeed,hfcont,hsums,?_⟩
  intro t ht n
  let m := idx t
  have htM : t≤r m := Classical.choose_spec (hcover t)
  have h := (seq m).2.1.equation t ⟨ht,htM⟩ n
  have he := rayNonlinear_agreeThrough c f (seq m).1 (r m) hfC (seq m).2.1.causal (hmatch m)
  rw [hmatch m t htM,he t htM]
  exact h

end KGActual

#print axioms KGActual.actual_global_real_ray_of_seed
