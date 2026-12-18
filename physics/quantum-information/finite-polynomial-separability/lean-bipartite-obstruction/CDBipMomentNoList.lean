import CDBipActualCross
import Mathlib.Algebra.MvPolynomial.Eval

open Set Filter Polynomial
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
namespace CDBipartite

local instance pRing1 : CommRing ℝ[X] := Polynomial.commRing
local instance pRing2 : CommRing ℝ[X][X] := Polynomial.commRing
local instance pRing3 : CommRing ℝ[X][X][X] := Polynomial.commRing
local instance pRing4 : CommRing SlopePoly := Polynomial.commRing

def evalAll (t s ε η : ℝ) : SlopePoly →+* ℝ :=
  ((evalRingHom η).comp (mapRingHom (evalRingHom ε))).comp
    ((mapRingHom (mapRingHom (evalRingHom s))).comp
      (mapRingHom (mapRingHom (mapRingHom (evalRingHom t)))))

theorem evalAll_apply (p : SlopePoly) (t s ε η : ℝ) :
    evalAll t s ε η p = cdEval p t s ε η := rfl

def kConst (r : ℝ) : SlopePoly := C (C (C (C r)))
def kT : SlopePoly := C (C (C X))
def kS : SlopePoly := C (C X)
def kE : SlopePoly := C X
def kY : SlopePoly := X

def directionParam (i : Fin 25) : SlopePoly :=
  if i=21 then 1 else if i=22 then kT else if i=23 then kT^2 else if i=24 then -kT+kS else 0

private theorem momentD_if (t s : ℝ) (i : Fin 25) :
    momentD t s i=(if i=21 then 1 else if i=22 then t else if i=23 then t^2 else if i=24 then -t+s else 0) := by
  fin_cases i <;> rfl

def liftParameter (J : V25) : Fin 25 → SlopePoly := fun i =>
  kConst (momentL i) + kY * (directionParam i + kE*kConst (J i-momentL i))

theorem evalLift (J : V25) (t s ε η : ℝ) (i : Fin 25) :
    evalAll t s ε η (liftParameter J i)=ell J t s ε η i := by
  change evalAll t s ε η (liftParameter J i) =
    momentL i + η * (momentD t s i + ε*(J i-momentL i))
  rw [momentD_if]
  simp only [liftParameter,map_add,map_mul]
  have hc (r : ℝ) : evalAll t s ε η (kConst r)=r := by simp [evalAll,kConst]
  have hy : evalAll t s ε η kY=η := by simp [evalAll,kY]
  have he : evalAll t s ε η kE=ε := by simp [evalAll,kE]
  rw [hc,hy,he,hc]
  have hd : evalAll t s ε η (directionParam i)=
    (if i=21 then 1 else if i=22 then t else if i=23 then t^2 else if i=24 then -t+s else 0) := by
    unfold directionParam
    split_ifs <;> simp [evalAll,kT,kS]
  rw [hd]

def pullToParameters (J : V25) (p : MvPolynomial (Fin 25) ℝ) : SlopePoly :=
  MvPolynomial.eval₂ (C.comp (C.comp (C.comp C))) (liftParameter J) p

theorem evalPulled (J : V25) (p : MvPolynomial (Fin 25) ℝ) (t s ε η : ℝ) :
    cdEval (pullToParameters J p) t s ε η = MvPolynomial.eval (ell J t s ε η) p := by
  rw [←evalAll_apply]
  unfold pullToParameters
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r
    simp [evalAll]
  · funext i
    exact evalLift J t s ε η i

theorem moment_conjunction_obstruction (P : Finset (MvPolynomial (Fin 25) ℝ)) :
    ¬∀ a : V25, a 0=1 → (a∈moments ↔ ∀ p∈P,0≤MvPolynomial.eval a p) := by
  classical
  intro h
  obtain ⟨J,hJ,hJp⟩ := actual_strict_reference
  let P' := P.image (pullToParameters J)
  have eqv (t s ε η : ℝ) :
      ell J t s ε η∈moments ↔ ∀ p∈P', 0≤ cdEval p t s ε η := by
    rw [h _ (mass_ell hJ t s ε η)]
    constructor
    · intro H p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [evalPulled]
      exact H q hq
    · intro H p hp
      rw [←evalPulled]
      exact H _ (Finset.mem_image_of_mem _ hp)
  apply cd_lexicographic_obstruction P'
  · intro t ht
    have hb : t*(1+t) < -t := by nlinarith [mul_neg_of_neg_of_pos ht.2 (show 0<1+t from by linarith [ht.1])]
    have hNear : ∀ᶠ s in 𝓝 (0:ℝ), t*(1+t)≤ -t+s := by
      have hc : Continuous (fun s : ℝ => -t+s) := by fun_prop
      exact hc.continuousAt.eventually (by simpa using le_mem_nhds hb)
    unfold Small
    filter_upwards [hNear] with s hs
    apply Filter.Eventually.of_forall
    intro ε
    by_cases hε : 0<ε
    · exact (approach_inside hJ hJp t s ε (Or.inr hs) hε).mono
        (fun η H _ _ hη=>(eqv t s ε η).mp (H hη))
    · exact Filter.Eventually.of_forall (fun _ _ hε' => (hε hε').elim)
  · intro t ht
    unfold Small
    apply Filter.Eventually.of_forall
    intro s
    apply Filter.Eventually.of_forall
    intro ε
    by_cases hs : 0<s <;> by_cases hε : 0<ε
    · exact (approach_inside hJ hJp t s ε (Or.inl hs.le) hε).mono
        (fun η H _ _ hη=>(eqv t s ε η).mp (H hη))
    · exact Filter.Eventually.of_forall (fun _ _ hε' => (hε hε').elim)
    · exact Filter.Eventually.of_forall (fun _ hs' => (hs hs').elim)
    · exact Filter.Eventually.of_forall (fun _ hs' => (hs hs').elim)
  · intro t ht
    unfold Small
    apply Filter.Eventually.of_forall
    intro s
    by_cases hs : s<0
    · filter_upwards [approach_outside hJ t s ht.1.le hs] with ε hε
      exact Filter.Eventually.of_forall (fun η _ _ hη => mt (eqv t s ε η).mpr (hε η hη))
    · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall (fun _ hs' => (hs hs').elim)

#print axioms moment_conjunction_obstruction
end CDBipartite
