import FA1FFrontStates
open scoped BigOperators
noncomputable section
namespace FA1FFront

abbrev FiniteState (N : ℕ) := Fin N → Bool

def restrictState (N : ℕ) (x : State) : FiniteState N := fun i=>x i.val

def extendState (N : ℕ) (u : FiniteState N) : State := fun i=> if h : i<N then u ⟨i,h⟩ else false

lemma restrict_extend (N : ℕ) (u : FiniteState N) :
    restrictState N (extendState N u)=u := by
  funext i
  simp [restrictState,extendState,i.isLt]

lemma extend_restrict_eq {N : ℕ} (x : State) {i : ℕ} (hi : i<N) :
    extendState N (restrictState N x) i=x i := by
  simp [extendState,restrictState,hi]

lemma generator_support_stable (m N : ℕ) (hm : m≤N) (q : ℝ) (f : State→ℝ)
    (hf : prefixObservable m f) (x : State) :
    frontGenerator N q f x=frontGenerator m q f x := by
  unfold frontGenerator
  congr 2
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
  intro i hi hx
  have hn : m ≤ i := Nat.le_of_not_gt (fun H=>hx (Finset.mem_range.mpr H))
  have E (b : Bool) : f (legalRefresh x i b)=f x := by
    apply hf
    intro j hj
    have H : j≠i := by omega
    simp [legalRefresh,H]
  simp only [E,sub_self,mul_zero,add_zero,ite_self]

/-- Finite physical front generator with the far missing bit healthy. Restrictions of
all the same clock updates, including moving-front push and pop, are used. -/
def matrixGenerator (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) (u : FiniteState N) : ℝ :=
  frontGenerator N q (f ∘ restrictState N) (extendState N u)

lemma matrixGenerator_consistent (m N : ℕ) (hm : m<N) (q : ℝ) (f : State→ℝ)
    (hf : prefixObservable m f) (x : State) :
    matrixGenerator N q (f ∘ extendState N) (restrictState N x)=frontGenerator m q f x := by
  have HE : (f ∘ extendState N) ∘ restrictState N = f := by
    funext x
    exact hf _ _ (fun i hi=>extend_restrict_eq x (hi.trans hm))
  unfold matrixGenerator
  rw [HE,generator_support_stable m N hm.le q f hf]
  exact frontGenerator_prefix m q f hf _ _ (fun i hi=>extend_restrict_eq x (hi.trans_le hm))

def cylinderPower (q : ℝ) (m : ℕ) (f : State→ℝ) : ℕ→State→ℝ
  | 0 => f
  | k+1 => frontGenerator (m+k) q (cylinderPower q m f k)

lemma cylinderPower_prefix (q : ℝ) (m : ℕ) (f : State→ℝ) (hf : prefixObservable m f) (k : ℕ) :
    prefixObservable (m+k) (cylinderPower q m f k) := by
  induction k with
  | zero => simpa [cylinderPower]
  | succ k ih =>
    simpa only [cylinderPower,Nat.add_succ] using
      frontGenerator_prefix (m+k) q (cylinderPower q m f k) ih

/-- Every finite physical truncation has exactly the same first k Taylor coefficients
on the cylinder test, once the discarded site is beyond the k-step influence region. -/
lemma matrixGenerator_iterate_exact (m N k : ℕ) (hN : m+k≤N) (q : ℝ)
    (f : State→ℝ) (hf : prefixObservable m f) (x : State) :
    (matrixGenerator N q)^[k] (f ∘ extendState N) (restrictState N x) =
      cylinderPower q m f k x := by
  induction k generalizing x with
  | zero =>
    exact hf _ _ (fun i hi=>extend_restrict_eq x (hi.trans_le (by simpa using hN)))
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have E : (matrixGenerator N q)^[k] (f ∘ extendState N) =
        cylinderPower q m f k ∘ extendState N := by
      funext u
      have E := ih (by omega) (extendState N u)
      rwa [restrict_extend] at E
    rw [E]
    exact matrixGenerator_consistent (m+k) N (by omega) q _
      (cylinderPower_prefix q m f hf k) x

end FA1FFront
