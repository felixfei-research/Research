import KleinGordonCausalConvolution

open scoped ENNReal NNReal Convolution
open MeasureTheory Filter Set
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

def Causal (f : ℝ→Wiener) : Prop := ∀ t,t<0→f t=0

def AgreeThrough (f g : ℝ→Wiener) (a : ℝ) : Prop := ∀ t,t≤a→f t=g t

theorem causal_zero : Causal (0:ℝ→Wiener) := fun _ _=>rfl

theorem causal_sub (f g : ℝ→Wiener) (hf : Causal f) (hg : Causal g) : Causal (f-g) := by
  intro t ht
  change f t-g t=0
  rw [hf t ht,hg t ht,sub_zero]

theorem causal_smul (f : ℝ→Wiener) (hf : Causal f) (z : ℂ) : Causal (z • f) := by
  intro t ht
  change z • f t=0
  rw [hf t ht,smul_zero]

theorem rayConv_causal (f g : ℝ→Wiener) (hf : Causal f) (hg : Causal g) : Causal (rayConv f g) :=
  fun x hx=>rayConv_support_lower f g 0 0 x hf hg (by linarith)

theorem rayConv_agreeThrough (f g u v : ℝ→Wiener) (a : ℝ)
    (hf : Causal f) (hg : Causal g) (hu : Causal u) (hv : Causal v)
    (h1 : AgreeThrough f u a) (h2 : AgreeThrough g v a) : AgreeThrough (rayConv f g) (rayConv u v) a := by
  intro x hx
  rw [rayConv_apply,rayConv_apply]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  by_cases hs : s<0
  · rw [hf s hs,hu s hs,wienerConvolution_zero_left,wienerConvolution_zero_left]
  by_cases hxs : x-s<0
  · rw [hg (x-s) hxs,hv (x-s) hxs,wienerConvolution_zero_right,wienerConvolution_zero_right]
  rw [h1 s (by linarith),h2 (x-s) (by linarith)]

/-- A factor supported strictly after `a` cannot see any difference between
inputs that agree through `a`, on the whole interval ending at `2a`. -/
theorem rayConv_tail_replace (d f g : ℝ→Wiener) (a : ℝ)
    (hd : ∀ s,s≤a→d s=0) (h : AgreeThrough f g a) : AgreeThrough (rayConv d f) (rayConv d g) (2*a) := by
  intro x hx
  rw [rayConv_apply,rayConv_apply]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  by_cases hs : s≤a
  · rw [hd s hs,wienerConvolution_zero_left,wienerConvolution_zero_left]
  · rw [h (x-s) (by linarith)]

theorem rayConv_smul_right (f g : ℝ→Wiener) (z : ℂ) : rayConv f (z • g)=z • rayConv f g := by
  funext t
  rw [Pi.smul_apply,rayConv_apply,rayConv_apply,←integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _=>wienerConvolution_smul_right z _ _)

theorem rayConv_sub_right (f g h : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) (hh : BoundedIntegrable h) :
    rayConv f (g-h)=rayConv f g-rayConv f h := by
  rw [sub_eq_add_neg,rayConv_add_right f g (-h) hf hg (boundedIntegrable_neg hh),sub_eq_add_neg]
  congr 1
  have he : (-h:ℝ→Wiener)=(-1:ℂ) • h := by funext t;simp
  rw [he,rayConv_smul_right,neg_one_smul]

theorem rayConv_sub_left (f g h : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g) (hh : BoundedIntegrable h) :
    rayConv (f-g) h=rayConv f h-rayConv g h := by
  rw [rayConv_comm (f-g) h,rayConv_sub_right h f g hh hf hg,rayConv_comm h f,rayConv_comm h g]

noncomputable def rayFold (f : ℝ→Wiener) (j : ℕ) : ℝ→Wiener :=
  match j with
  | 0=>0
  | 1=>f
  | j+2=>rayConv f (rayFold f (j+1))

theorem rayFold_boundedIntegrable (f : ℝ→Wiener) (hf : BoundedIntegrable f) (j : ℕ) : BoundedIntegrable (rayFold f j) := by
  induction j with
  | zero => exact boundedIntegrable_zero
  | succ j ih =>
    cases j with
    | zero => exact hf
    | succ j => exact rayConv_boundedIntegrable hf ih

theorem rayFold_causal (f : ℝ→Wiener) (hf : Causal f) (j : ℕ) : Causal (rayFold f j) := by
  induction j with
  | zero => exact causal_zero
  | succ j ih =>
    cases j with
    | zero => exact hf
    | succ j => exact rayConv_causal _ _ hf ih

theorem rayFold_agreeThrough (f g : ℝ→Wiener) (a : ℝ) (hf : Causal f) (hg : Causal g)
    (h : AgreeThrough f g a) (j : ℕ) : AgreeThrough (rayFold f j) (rayFold g j) a := by
  induction j with
  | zero => intro x hx;rfl
  | succ j ih =>
    cases j with
    | zero => exact h
    | succ j => exact rayConv_agreeThrough _ _ _ _ a hf (rayFold_causal f hf _) hg (rayFold_causal g hg _) h ih

/-- Exact finite-fold nonlinear tail split. If the two genuine causal inputs
agree on the old interval, then on a new step ending before twice the old
interval length their full j-fold difference is *linear* in the tail
and given by j times the convolution with the known old (j−1)-fold.
No pointwise linear approximation, analytic continuation or smallness is assumed. -/
theorem actual_rayFold_tail_difference (f g : ℝ→Wiener) (a : ℝ) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g)
    (hfc : Causal f) (hgc : Causal g) (h : AgreeThrough f g a) (j : ℕ) (hj : 2≤j) :
    AgreeThrough (rayFold f j-rayFold g j) ((j:ℂ) • rayConv (f-g) (rayFold g (j-1))) (2*a) := by
  have hd : ∀ s,s≤a→(f-g) s=0 := by intro s hs;change f s-g s=0;rw [h s hs,sub_self]
  have hfd := boundedIntegrable_sub hf hg
  have hdc := causal_sub f g hfc hgc
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => omega
    | succ j =>
      have he : rayFold f (j+1+1)-rayFold g (j+1+1)=
          rayConv (f-g) (rayFold f (j+1))+rayConv g (rayFold f (j+1)-rayFold g (j+1)) := by
        change rayConv f (rayFold f (j+1))-rayConv g (rayFold g (j+1))=_
        rw [rayConv_sub_left f g _ hf hg (rayFold_boundedIntegrable f hf _),rayConv_sub_right g _ _ hg (rayFold_boundedIntegrable f hf _) (rayFold_boundedIntegrable g hg _)]
        abel
      have htail := rayConv_tail_replace (f-g) (rayFold f (j+1)) (rayFold g (j+1)) a hd (rayFold_agreeThrough f g a hfc hgc h _)
      intro x hx
      rw [he]
      change rayConv (f-g) (rayFold f (j+1)) x+rayConv g (rayFold f (j+1)-rayFold g (j+1)) x = _
      rw [htail x hx]
      by_cases hz : j=0
      · subst j
        simp only [rayFold,Nat.reduceAdd,Nat.cast_ofNat,Pi.smul_apply]
        rw [rayConv_comm g (f-g)]
        exact two_smul ℂ _ |>.symm
      · have hrec := ih (by omega)
        have hlocal := rayConv_agreeThrough g (rayFold f (j+1)-rayFold g (j+1)) g
          (((j+1:ℕ):ℂ) • rayConv (f-g) (rayFold g (j+1-1))) (2*a) hgc
          (causal_sub _ _ (rayFold_causal f hfc _) (rayFold_causal g hgc _)) hgc
          (causal_smul _ (rayConv_causal _ _ hdc (rayFold_causal g hgc _)) _)
          (fun _ _=>rfl) hrec
        rw [hlocal x hx,rayConv_smul_right]
        have hcv : rayConv g (rayConv (f-g) (rayFold g (j+1-1)))=rayConv (f-g) (rayFold g (j+1)) := by
          rw [←rayConv_assoc g (f-g) _ hg hfd (rayFold_boundedIntegrable g hg _),rayConv_comm g (f-g),rayConv_assoc (f-g) g _ hfd hg (rayFold_boundedIntegrable g hg _)]
          have hfold : rayConv g (rayFold g (j+1-1))=rayFold g (j+1) := by cases j <;> simp_all [rayFold]
          rw [hfold]
        rw [hcv]
        change _+((j+1:ℕ):ℂ) • rayConv (f-g) (rayFold g (j+1)) x = ((j+1+1:ℕ):ℂ) • rayConv (f-g) (rayFold g (j+1+1-1)) x
        rw [Nat.add_sub_cancel]
        have hcast : ((j+1+1:ℕ):ℂ)=1+((j+1:ℕ):ℂ) := by push_cast;ring
        rw [hcast,add_smul,one_smul]

end KGActual

#print axioms KGActual.actual_rayFold_tail_difference
