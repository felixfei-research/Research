import RobinThinDomain

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace RobinThin

noncomputable def thinEuclidDistance {k : ℕ} (u v : ThinPoint k) : ℝ :=
  Real.sqrt ((u.1-v.1)^2+ ∑ j : Fin (k+2), (u.2 j-v.2 j)^2)

def thinDistanceValues (k : ℕ) (D ε : ℝ) : Set ℝ :=
  {t | ∃ u∈thinCutCube k D ε,∃ v∈thinCutCube k D ε,t=thinEuclidDistance u v}

noncomputable def thinRawDiameter (k : ℕ) (D ε : ℝ) : ℝ :=
  sSup (thinDistanceValues k D ε)

theorem thinEuclidDistance_upper {k : ℕ} {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {u v : ThinPoint k} (hu : u∈thinCutCube k D ε) (hv : v∈thinCutCube k D ε) :
    thinEuclidDistance u v≤Real.sqrt (D^2+4*(k+2)*ε^2) := by
  have hX : |u.1-v.1|≤D := (abs_sub _ _).trans (by have h1 := hu.1; have h2 := hv.1; linarith)
  have hY j : |u.2 j-v.2 j|≤2*ε := (abs_sub _ _).trans (by have h1 := hu.2.1 j; have h2 := hv.2.1 j; linarith)
  have hX' := pow_le_pow_left₀ (abs_nonneg _) hX 2
  rw [sq_abs] at hX'
  have hY' j := pow_le_pow_left₀ (abs_nonneg _) (hY j) 2
  have hs : (∑ j : Fin (k+2), (u.2 j-v.2 j)^2)≤ (k+2:ℝ)*(2*ε)^2 := by
    have H := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin (k+2)))) => by
      simpa only [sq_abs] using hY' j)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] using H
  unfold thinEuclidDistance
  apply Real.sqrt_le_sqrt
  exact (add_le_add hX' hs).trans_eq (by ring)

theorem thinRawDiameter_bounds (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    D≤thinRawDiameter k D ε ∧ thinRawDiameter k D ε≤Real.sqrt (D^2+4*(k+2)*ε^2) := by
  have hBound : BddAbove (thinDistanceValues k D ε) := ⟨_,fun t ht => by
    obtain ⟨u,hu,v,hv,rfl⟩ := ht
    exact thinEuclidDistance_upper hD hε hu hv⟩
  have hN : (thinDistanceValues k D ε).Nonempty :=
    ⟨_,0,thinCutCube_origin k hD hε,0,thinCutCube_origin k hD hε,rfl⟩
  refine ⟨?_,csSup_le hN (fun t ht => ?_)⟩
  swap
  · obtain ⟨u,hu,v,hv,rfl⟩ := ht
    exact thinEuclidDistance_upper hD hε hu hv
  by_contra! H
  let d := thinRawDiameter k D ε
  let r := (max d 0+D)/2
  have hmax : max d 0<D := max_lt_iff.mpr ⟨H,hD⟩
  have hr : 0<r := by have := le_max_right d 0; dsimp [r]; linarith
  have hrD : r<D := by dsimp [r]; linarith
  have hdr : d<r := by have := le_max_left d 0; dsimp [r]; linarith
  let u : ThinPoint k := (r/2,0)
  let v : ThinPoint k := (-r/2,0)
  have hAxis (t : ℝ) (ht : |t|<D/2) : (t,0)∈thinCutCube k D ε := by
    have hshape := shape_bounds hD ht.le
    change |t|<D/2 ∧ _ ∧ _ ∧ _
    simp only [Prod.snd_zero,PiLp.zero_apply,abs_zero,add_zero,sub_zero]
    exact ⟨ht,fun _ => hε,mul_pos hε (by have := hshape.2; linarith),
      mul_pos hε (by have := hshape.2; linarith)⟩
  have hu : u∈thinCutCube k D ε := hAxis _ (by
    rw [abs_of_pos (by positivity : 0<r/2)]; linarith)
  have hv : v∈thinCutCube k D ε := hAxis _ (by
    rw [abs_of_neg (by linarith : -r/2<0)]; linarith)
  have hd : thinEuclidDistance u v=r := by
    unfold thinEuclidDistance
    simp only [u,v,PiLp.zero_apply,sub_self,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,add_zero]
    rw [show r/2 - -r/2=r by ring,Real.sqrt_sq_eq_abs,abs_of_pos hr]
  have hh : r≤d := le_csSup hBound ⟨u,hu,v,hv,hd.symm⟩
  exact (not_lt_of_ge hh) hdr

end RobinThin
