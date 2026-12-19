import QMCBoolCells
import Mathlib.Analysis.InnerProductSpace.PiL2
open Set
namespace QMCFinite
noncomputable section

abbrev Point := Fin 3→ℝ
abbrev Spin := Fin 2→Point
abbrev Config := Spin×Spin

def swapBlock (x : Spin) : Spin := fun i=> if i=0 then x 1 else x 0
def spinAct (b : Bool) (x : Spin) := if b then swapBlock x else x
def spinPairAct (b : Bool×Bool) (x : Config) := (spinAct b.1 x.1,spinAct b.2 x.2)
def spinOdd (b : Bool×Bool) : Bool := xor b.1 b.2

lemma block_involution : Function.Involutive swapBlock := by
  intro x
  funext i
  fin_cases i <;> simp [swapBlock,show (1:Fin 2)≠0 by decide]

lemma spin_involution (b : Bool) : Function.Involutive (spinAct b) := by
  cases b
  · intro x; rfl
  · exact block_involution

lemma spinAct_continuous (b : Bool) : Continuous (spinAct b) := by
  cases b
  · exact continuous_id
  · unfold spinAct swapBlock
    simp only [Bool.true_eq,if_true]
    exact continuous_pi (fun i => by split <;> exact continuous_apply _)

lemma pairAct_continuous (b : Bool×Bool) : Continuous (spinPairAct b) :=
  ((spinAct_continuous _).comp continuous_fst).prodMk ((spinAct_continuous _).comp continuous_snd)

lemma pairAct_involution (b : Bool×Bool) : Function.Involutive (spinPairAct b) :=
  fun x => Prod.ext (spin_involution b.1 x.1) (spin_involution b.2 x.2)

def determinant (p q : Point→ℝ) (x : Spin) :=
  (p (x 0)*q (x 1)-p (x 1)*q (x 0))/Real.sqrt 2

lemma determinant_swap (p q : Point→ℝ) (x : Spin) :
    determinant p q (swapBlock x) = -determinant p q x := by
  simp [determinant,swapBlock,show (1:Fin 2)≠0 by decide]
  ring

lemma determinant_continuous {p q : Point→ℝ}
    (hp : Continuous p) (hq : Continuous q) : Continuous (determinant p q) := by
  unfold determinant
  fun_prop

def oldWave (φ : Spin→ℝ) (x : Config) := φ x.1*φ x.2
def labelSet {X : Type*} (u : X→ℝ) (a : Bool) := if a then plus u else minus u
def oldLabel (φ : Spin→ℝ) (a b : Bool) : Set Config := labelSet φ a ×ˢ labelSet φ b

lemma oldLabel_paths {φ : Spin→ℝ} (h : ∀ a, IsPathConnected (labelSet φ a)) (a b : Bool) :
    IsPathConnected (oldLabel φ a b) := by
  obtain ⟨x,hx,hxj⟩ := h a
  obtain ⟨y,hy,hyj⟩ := h b
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  rintro ⟨r,s⟩ ⟨hr,hs⟩
  let A := hxj hr
  let B := hyj hs
  exact ⟨A.somePath.prod B.somePath,fun t=>⟨A.somePath_mem t,B.somePath_mem t⟩⟩

lemma label_of_sign {u : Spin→ℝ} {x y : Spin} (a : Bool)
    (hx : x∈labelSet u a) (hs : (u x<0 → u y<0) ∧ (0<u x → 0<u y)) :
    y∈labelSet u a := by
  cases a
  · exact hs.1 hx
  · exact hs.2 hx

lemma oldLabel_nonnode {φ : Spin→ℝ} (a b : Bool) :
    oldLabel φ a b ⊆ nonnode (oldWave φ) := by
  have h (a : Bool) {x : Spin} (hx : x∈labelSet φ a) : φ x≠0 := by
    cases a
    · exact ne_of_lt hx
    · exact ne_of_gt hx
  exact fun _ hx => mul_ne_zero (h a hx.1) (h b hx.2)

theorem old_label_is_component {φ : Spin→ℝ} (hC : Continuous φ)
    (h : ∀ a, IsPathConnected (labelSet φ a)) {x : Config} {a b : Bool} (hx : x∈oldLabel φ a b) :
    connectedComponentIn (nonnode (oldWave φ)) x = oldLabel φ a b := by
  have h1 : nonnode (oldWave φ) ⊆ nonnode (fun x : Config => φ x.1) :=
    fun _ h => left_ne_zero_of_mul h
  have h2 : nonnode (oldWave φ) ⊆ nonnode (fun x : Config => φ x.2) :=
    fun _ h => right_ne_zero_of_mul h
  have same {f : Config→ℝ} (hf : Continuous f)
      (hin : nonnode (oldWave φ) ⊆ nonnode f) {y : Config}
      (hy : y∈connectedComponentIn (nonnode (oldWave φ)) x) :
      (f x<0 → f y<0) ∧ (0<f x → 0<f y) := by
    have hy' : y ∈ connectedComponentIn (nonnode f) x := connectedComponentIn_mono x hin hy
    have hneg : nonnode (fun z : Config=> -f z)=nonnode f := by ext a; simp [nonnode]
    refine ⟨opposite_component hf hy',fun hx' => ?_⟩
    have hh : y∈connectedComponentIn (nonnode (fun z : Config=> -f z)) x := by rwa [hneg]
    exact neg_neg_iff_pos.mp (opposite_component hf.neg hh (neg_lt_zero.mpr hx'))
  refine Set.Subset.antisymm (fun y hy => ⟨label_of_sign a hx.1 ?_,label_of_sign b hx.2 ?_⟩)
    ((oldLabel_paths h a b).isConnected.isPreconnected.subset_connectedComponentIn hx (oldLabel_nonnode a b))
  · exact same (hC.comp continuous_fst) h1 hy
  · exact same (hC.comp continuous_snd) h2 hy

end
end QMCFinite
