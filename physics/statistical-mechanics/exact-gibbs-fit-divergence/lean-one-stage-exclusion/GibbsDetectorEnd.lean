import GibbsDetector
open scoped BigOperators
open Fin.NatCast
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ

theorem localBlock_cost_quotient (f : A) (x : Configuration) :
    |GibbsFlip.cost (localBlockEnergy f) x| ≤ 2*quotientNorm (blockInteraction f) := by
  obtain ⟨u,hu⟩ := cyclic_embedding_realizes_neighborhood k x
  have he := cyclicEnergy_update_cost f k u
  have hloc (b : Bool) :
      localBlockEnergy f (cyclicEmbedding (Function.update u 0 b) 0) =
        localBlockEnergy f (GibbsFlip.put x b) :=
    localBlock_local f _ _ (cyclic_update_agrees_local k x b u hu)
  rw [hloc,hloc] at he
  unfold GibbsFlip.cost
  rw [← he]
  by_cases h : u 0 = true
  · have hu' : Function.update u 0 true = u := by
      funext j
      by_cases hj : j=0
      · subst j; simp [h]
      · simp [Function.update_of_ne hj]
    have hf' : Function.update u 0 false = flip 0 u := by simp [flip,h]
    rw [hu',hf',abs_sub_comm]
    exact quotient_cyclic_local_flip f k u 0
  · have h₀ : u 0 = false := by cases h' : u 0 <;> simp_all
    have hu' : Function.update u 0 false = u := by
      funext j
      by_cases hj : j=0
      · subst j; simp [h₀]
      · simp [Function.update_of_ne hj]
    have hf' : Function.update u 0 true = flip 0 u := by simp [flip,h₀]
    rw [hu',hf']
    exact quotient_cyclic_local_flip f k u 0

theorem localBlock_detector_quotient (f : A) (r : ℤ) :
    |GibbsFlip.detect r (localBlockEnergy f)| ≤ 4*quotientNorm (blockInteraction f) := by
  have p := localBlock_cost_quotient f GibbsFlip.allPlus
  have q := localBlock_cost_quotient f (GibbsFlip.blocked r)
  exact (abs_sub _ _).trans (by linarith [p,q])

def ShortBlock (R : ℕ) (f : A) : Prop :=
  ∀ b c : Block k, (∀ i : Fin (k+1), i.val ≤ R → b i=c i) → f b=f c

theorem short_localBlock_flip_cost_local (R : ℕ) (f : A) (h : ShortBlock R f)
    (x y : Configuration) (hx : ∀ i : ℤ, -(R:ℤ) ≤ i → i ≤ R → x i=y i) :
    GibbsFlip.cost (localBlockEnergy f) x = GibbsFlip.cost (localBlockEnergy f) y := by
  unfold GibbsFlip.cost localBlockEnergy
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val ≤ R
  · have hbc (b : Bool) :
      f (fun i => GibbsFlip.put x b ((i.val:ℤ)-(j.val:ℤ))) =
        f (fun i => GibbsFlip.put y b ((i.val:ℤ)-(j.val:ℤ))) := by
      apply h
      intro i hi
      unfold GibbsFlip.put
      split
      · rfl
      · exact hx _ (by omega) (by omega)
    rw [hbc true,hbc false]
  · have hbb (z : Configuration) :
      f (fun i => GibbsFlip.put z true ((i.val:ℤ)-(j.val:ℤ))) =
        f (fun i => GibbsFlip.put z false ((i.val:ℤ)-(j.val:ℤ))) := by
      apply h
      intro i hi
      simp [GibbsFlip.put,show (i.val:ℤ)-(j.val:ℤ) ≠ 0 by omega]
    rw [hbb x,hbb y,sub_self,sub_self]

theorem detector_shortBlock (R : ℕ) (f : A) (h : ShortBlock R f) :
    GibbsFlip.detect R (localBlockEnergy f)=0 := by
  unfold GibbsFlip.detect
  rw [short_localBlock_flip_cost_local R f h GibbsFlip.allPlus (GibbsFlip.blocked R)
    (fun i h1 h2 => by simp [GibbsFlip.allPlus,GibbsFlip.blocked,h1,h2]),sub_self]

theorem localBlockEnergy_rare (x : Configuration) :
    localBlockEnergy (wholeWordPenalty (k:=k)) x = GibbsFlip.Y (k+1) x := by
  classical
  unfold localBlockEnergy GibbsFlip.Y
  trans ∑ j ∈ Finset.range (k+1), wholeWordPenalty (k:=k) (fun i => x ((i.val:ℤ)-(j:ℤ)))
  · exact Fin.sum_univ_eq_sum_range (fun j : ℕ => wholeWordPenalty (k:=k) (fun i => x ((i.val:ℤ)-(j:ℤ)))) _
  apply Finset.sum_congr rfl
  intro j hj
  have hn : j < k+1 := Finset.mem_range.mp hj
  simp [wholeWordPenalty,GibbsFlip.localY,GibbsFlip.window,hn]

theorem detector_word_eq_one (r : ℤ) (hr : 0 ≤ r) (hm : 2*r+1 < ((k+1:ℕ):ℤ)) :
    GibbsFlip.detect r (localBlockEnergy (wholeWordPenalty (k:=k))) = 1 := by
  have h : localBlockEnergy (wholeWordPenalty (k:=k)) = GibbsFlip.Y (k+1) :=
    funext localBlockEnergy_rare
  rw [h]
  exact GibbsFlip.detectY (k+1) r hr hm
end GibbsFit.Binary
