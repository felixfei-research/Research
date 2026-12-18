import CDBipPhysPSD
import CDBipMomentNoList

open Set Filter Polynomial Complex
open scoped Topology BigOperators
noncomputable section
namespace CDBipartite

abbrev MatrixCoord (I : Type*) := (I×I)×Bool

def coords {I : Type*} (M : Matrix I I ℂ) (i : MatrixCoord I) : ℝ :=
  if i.2 then (M i.1.1 i.1.2).im else (M i.1.1 i.1.2).re

def toScalarPoly {r s : ℕ} (h : r+s=4) (i : MatrixCoord (PairIdx r s)) :
    MvPolynomial (Fin 25) ℝ :=
  ∑ j : Fin 25, MvPolynomial.C (coords (physMatrix h (Pi.single j 1)) i) * MvPolynomial.X j

theorem evalScalarPoly {r s : ℕ} (h : r+s=4) (i : MatrixCoord (PairIdx r s)) (m : V25) :
    MvPolynomial.eval m (toScalarPoly h i)=coords (physMatrix h m) i := by
  let realF : V25→ₗ[ℝ] ℝ :=
    (if i.2 then Complex.imCLM.toLinearMap else Complex.reCLM.toLinearMap).comp
      (((LinearMap.proj i.1.2).comp (LinearMap.proj i.1.1)).comp (physLin h))
  have hF (v : V25) : realF v=coords (physMatrix h v) i := by
    unfold realF coords
    cases hi:i.2 <;> simp [hi,physLin] <;> rfl
  have h := dual_is_pairing realF.toContinuousLinearMap m
  change realF m=pair25 (fun j=>realF (Pi.single j 1)) m at h
  rw [hF] at h
  rw [h]
  simp [toScalarPoly,pair25,hF]

def toMomentPoly {r s : ℕ} (h : r+s=4)
    (p : MvPolynomial (MatrixCoord (PairIdx r s)) ℝ) : MvPolynomial (Fin 25) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (toScalarPoly h) p

theorem evalMomentPoly {r s : ℕ} (h : r+s=4)
    (p : MvPolynomial (MatrixCoord (PairIdx r s)) ℝ) (m : V25) :
    MvPolynomial.eval m (toMomentPoly h p)=MvPolynomial.eval (coords (physMatrix h m)) p := by
  unfold toMomentPoly
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c; simp
  · funext i; exact evalScalarPoly h i m

theorem matrix_conjunction_obstruction {r s : ℕ} (h : r+s=4)
    (hSlice : ∀ m, physMatrix h m∈sep r s ↔ m∈moments)
    (P : Finset (MvPolynomial (MatrixCoord (PairIdx r s)) ℝ)) :
    ¬∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A →
      (A∈sep r s ↔ ∀ p∈P, 0≤MvPolynomial.eval (coords A) p) := by
  classical
  intro hTest
  obtain ⟨J,hJ,hJp⟩ := actual_strict_reference
  let pull := fun p=>pullToParameters J (toMomentPoly h p)
  let P' := P.image pull
  have equ (t s' ε η : ℝ) (hd : density (physMatrix h (ell J t s' ε η))) :
      ell J t s' ε η∈moments ↔ ∀ p∈P', 0≤cdEval p t s' ε η := by
    rw [←hSlice,hTest _ hd]
    constructor
    · intro ht p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [show pull q=pullToParameters J (toMomentPoly h q) by rfl,evalPulled,evalMomentPoly]
      exact ht q hq
    · intro ht p hp
      have hv := ht (pull p) (Finset.mem_image_of_mem _ hp)
      simpa only [pull,evalPulled,evalMomentPoly] using hv
  have hInside (t s ε : ℝ) (hS : 0≤s ∨ t*(1+t)≤-t+s) (hε : 0<ε) :
      ∀ᶠ η in 𝓝 (0:ℝ), 0<η→ ∀ p∈P',0≤cdEval p t s ε η := by
    filter_upwards [approach_inside hJ hJp t s ε hS hε,approach_density h hJ t s ε] with η hη hd
    exact fun hη0=>(equ t s ε η hd).mp (hη hη0)
  have hOutside (t s : ℝ) (ht : 1≤t) (hs : s<0) :
      ∀ᶠ ε in 𝓝 (0:ℝ), ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ¬ ∀ p∈P',0≤cdEval p t s ε η := by
    filter_upwards [approach_outside hJ t s ht hs] with ε he
    filter_upwards [approach_density h hJ t s ε] with η hD
    exact fun hη => mt (equ t s ε η hD).mpr (he η hη)
  apply cd_lexicographic_obstruction P'
  · intro t ht
    have hb : t*(1+t)< -t := by
      nlinarith [mul_neg_of_neg_of_pos ht.2 (show 0<1+t from by linarith [ht.1])]
    have near : ∀ᶠ s in 𝓝 (0:ℝ), t*(1+t)≤-t+s := by
      have hc : Continuous (fun s : ℝ=>-t+s) := by fun_prop
      exact hc.continuousAt.eventually (by simpa using le_mem_nhds hb)
    unfold Small
    filter_upwards [near] with s hs
    apply Eventually.of_forall
    intro ε
    by_cases hε : 0<ε
    · exact (hInside t s ε (Or.inr hs) hε).mono fun _ he _ _ hη=>he hη
    · exact Eventually.of_forall (fun _ _ hε' => (hε hε').elim)
  · intro t ht
    unfold Small
    apply Eventually.of_forall
    intro s
    apply Eventually.of_forall
    intro ε
    by_cases hs : 0<s <;> by_cases hε : 0<ε
    · exact (hInside t s ε (Or.inl hs.le) hε).mono fun _ he _ _ hη=>he hη
    · exact Eventually.of_forall (fun _ _ hε' => (hε hε').elim)
    · exact Eventually.of_forall (fun _ hs' => (hs hs').elim)
    · exact Eventually.of_forall (fun _ hs' => (hs hs').elim)
  · intro t ht
    unfold Small
    apply Eventually.of_forall
    intro s
    by_cases hs : s<0
    · filter_upwards [hOutside t s ht.1.le hs] with ε he
      exact he.mono fun _ hη _ _ hη0 => hη hη0
    · exact Eventually.of_forall fun _ => Eventually.of_forall (fun _ hs' => (hs hs').elim)

theorem two_by_four_not_basic_closed
    (P : Finset (MvPolynomial (MatrixCoord (PairIdx 1 3)) ℝ)) :
    ¬∀ A : Matrix (PairIdx 1 3) (PairIdx 1 3) ℂ, density A →
      (A∈sep 1 3 ↔ ∀ p∈P, 0≤MvPolynomial.eval (coords A) p) :=
  matrix_conjunction_obstruction (by decide) sep_one_three_iff P

theorem three_by_three_not_basic_closed
    (P : Finset (MvPolynomial (MatrixCoord (PairIdx 2 2)) ℝ)) :
    ¬∀ A : Matrix (PairIdx 2 2) (PairIdx 2 2) ℂ, density A →
      (A∈sep 2 2 ↔ ∀ p∈P, 0≤MvPolynomial.eval (coords A) p) :=
  matrix_conjunction_obstruction (by decide) sep_two_two_iff P

#print axioms two_by_four_not_basic_closed
#print axioms three_by_three_not_basic_closed
end CDBipartite
