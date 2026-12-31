import CDMixedPhysicalPullback
import Mathlib.Analysis.Convex.Topology

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace CDBipartite

variable {I : Type*} [Fintype I]

theorem mixedMoment_affine_open (L : V25 →ₗ[ℝ] (I→ℝ)) (c : I→ℝ)
    (S U : Set (I→ℝ)) (hS : IsClosed S) (hSc : Convex ℝ S)
    (hU : IsOpen U) (hUL : c + L momentL ∈ U)
    (hA : ∀ m : V25, m 0=1 → (c+L m ∈ S ↔ m∈moments))
    (R : I→ℝ) (hR : R ∈ interior S)
    {K : Type*} [Fintype K] (p : K → MvPolynomial I ℝ)
    (hP : ∀ j, MvPolynomial.eval R (p j)≠0)
    (hT : ∀ x∈U∩interior S,∀ j,0≤MvPolynomial.eval x (p j)) :
    ∃ x∈U, x∉S ∧ ∀ j,0<MvPolynomial.eval x (p j) := by
  classical
  obtain ⟨J,hJ,hJp⟩ := actual_strict_reference
  let A (t s e y : ℝ) := c + L (ell J t s e y)
  let B (t s e y z : ℝ) := (1-z) • A t s e y + z • R
  let Q (j : K) := mixedAffinePull L c R J (p j)
  let P := Finset.univ.image Q
  have hPne : ∀ q∈P,q≠0 := by
    intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact mixedAffinePull_nonzero L c R J (p j) (hP j)
  have hEval (j : K) (t s e y z : ℝ) :
      mixEval t s e y z (Q j) = MvPolynomial.eval (B t s e y z) (p j) :=
    eval_mixedAffinePull L c R J (p j) t s e y z
  have ha (t s e y : ℝ) : A t s e y∈S ↔ ell J t s e y∈moments :=
    hA _ (mass_ell hJ t s e y)
  have hAU (t s e : ℝ) : ∀ᶠ y in 𝓝 (0:ℝ), A t s e y ∈ U := by
    have hc : Continuous fun y : ℝ => A t s e y := by
      have h : Continuous fun y : ℝ => ell J t s e y :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact continuous_const.add (L.continuous_of_finiteDimensional.comp h)
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [A,ell] using hUL))
  have hBU (t s e y : ℝ) (hAu : A t s e y∈U) :
      ∀ᶠ z in 𝓝 (0:ℝ), B t s e y z ∈ U := by
    have hc : Continuous (B t s e y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [B] using hAu))
  have hBz (t s e y : ℝ) (hAu : A t s e y∈U) (hAs : A t s e y∈S) :
      ∀ᶠ z in 𝓝 (0:ℝ), 0<z → ∀ q∈P,0≤mixEval t s e y z q := by
    filter_upwards [hBU t s e y hAu,gt_mem_nhds (by norm_num : (0:ℝ)<1)] with z hU' hz hp q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    rw [hEval]
    exact hT _ ⟨hU',hSc.combo_self_interior_mem_interior hAs hR
      (sub_nonneg.mpr hz.le) hp (sub_add_cancel 1 z)⟩ j
  have hBo (t s e y : ℝ) (hAu : A t s e y∈U) (hAs : A t s e y∉S) :
      ∀ᶠ z in 𝓝 (0:ℝ), B t s e y z ∈ U ∧ B t s e y z ∉ S := by
    have hc : Continuous (B t s e y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have h : ∀ᶠ z in 𝓝 (0:ℝ), B t s e y z ∈ Sᶜ :=
      hc.continuousAt.preimage_mem_nhds (hS.isOpen_compl.mem_nhds (by simpa [B] using hAs))
    exact (hBU t s e y hAu).and h
  have hInside (t s e : ℝ) (hs : 0≤s ∨ t*(1+t)≤-t+s) (he : 0<e) :
      ∀ᶠ y in 𝓝 (0:ℝ), ∀ᶠ z in 𝓝 (0:ℝ), 0<y → 0<z → ∀ q∈P,0≤mixEval t s e y z q := by
    filter_upwards [hAU t s e,approach_inside hJ hJp t s e hs he] with y hAu hAs
    by_cases hy : 0<y
    · exact (hBz t s e y hAu ((ha _ _ _ _).mpr (hAs hy))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hy h).elim
  have hLeft (t : ℝ) (ht : t∈Ioo (-1:ℝ) 0) :
      MixedSmall (fun s e y z=> s≠0 → 0<e → 0<y → 0<z → ∀ q∈P,0≤mixEval t s e y z q) := by
    have hb : t*(1+t) < -t := by
      nlinarith [mul_neg_of_neg_of_pos ht.2 (show 0<1+t from by linarith [ht.1])]
    have near : ∀ᶠ s in 𝓝 (0:ℝ), t*(1+t)≤-t+s := by
      have hc : Continuous (fun s : ℝ=>-t+s) := by fun_prop
      exact hc.continuousAt.eventually (by simpa using le_mem_nhds hb)
    unfold MixedSmall
    filter_upwards [near] with s hs
    apply Eventually.of_forall
    intro e
    by_cases he : 0<e
    · exact (hInside t s e (Or.inr hs) he).mono fun _ hh => hh.mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h => (he h).elim
  have hRight (t : ℝ) (_ht : t∈Ioo (1:ℝ) 2) :
      MixedSmall (fun s e y z=>0<s → 0<e → 0<y → 0<z → ∀ q∈P,0≤mixEval t s e y z q) := by
    unfold MixedSmall
    apply Eventually.of_forall
    intro s
    apply Eventually.of_forall
    intro e
    by_cases hs : 0<s
    · by_cases he : 0<e
      · exact (hInside t s e (Or.inl hs.le) he).mono fun _ hh => hh.mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h => (he h).elim
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hs h).elim
  have hOutside (t : ℝ) (ht : t∈Ioo (1:ℝ) 2) :
      MixedSmall (fun s e y z=>s<0 → 0<e → 0<y → 0<z →
       B t s e y z∈U ∧ B t s e y z∉S) := by
    unfold MixedSmall
    apply Eventually.of_forall
    intro s
    by_cases hs : s<0
    · filter_upwards [approach_outside hJ t s ht.1.le hs] with e he
      filter_upwards [hAU t s e] with y hy
      by_cases hy0 : 0<y
      · exact (hBo t s e y hy (fun H => he y hy0 ((ha _ _ _ _).mp H))).mono fun _ h _ _ _ _ => h
      · exact Eventually.of_forall fun _ _ _ h => (hy0 h).elim
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hs h).elim
  obtain ⟨t,s,e,y,z,_,_,_,_,_,hB,hPass⟩ := mixed_five_witness P hPne
    (fun t s e y z=>B t s e y z∈U ∧ B t s e y z∉S) hLeft hRight hOutside
  refine ⟨B t s e y z,hB.1,hB.2,?_⟩
  intro j
  rw [←hEval]
  exact hPass (Q j) (Finset.mem_image_of_mem Q (Finset.mem_univ j))

#print axioms mixedMoment_affine_open
end CDBipartite
