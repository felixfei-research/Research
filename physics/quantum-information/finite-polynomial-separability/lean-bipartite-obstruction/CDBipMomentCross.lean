import CDBipMomentBody

open Set Filter
open scoped Topology
noncomputable section
namespace CDBipartite

theorem actual_strict_reference :
    ∃ J : V25, J∈moments ∧ ∀ a∈unitCert, 0<pair25 a J := by
  classical
  let U := fun p : omega => {a : V25 | 0<pair25 a (featXYZ p)}
  have hOp (p : omega) : IsOpen (U p) :=
    isOpen_lt continuous_const (pair_left_continuous (featXYZ p))
  have hCov : unitCert ⊆ ⋃ p, U p := by
    intro a ha
    have ha0 : a≠0 := by
      intro hh
      have hz := ha.1
      rw [hh] at hz
      simp at hz
    obtain ⟨x,y,z,hS,hV⟩ := feat_total a ha0
    let p : omega := ⟨(x,y,z),hS⟩
    have hN : 0≤pair25 a (featXYZ p) := ha.2 p p.2
    exact Set.mem_iUnion.mpr ⟨p,hN.lt_of_ne hV.symm⟩
  obtain ⟨A,hA⟩ := compact_unitCert.elim_finite_subcover U hOp hCov
  let p0 : omega := ⟨(1,1,1),by norm_num [omega,SphereQuartic]⟩
  let B := insert p0 A
  let c : ℝ := (B.card:ℝ)⁻¹
  let J : V25 := ∑ p∈B, c • featXYZ p
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  have hC : 0<c := inv_pos.mpr (by exact_mod_cast hB.card_pos)
  have hsum : ∑ _p∈B, c = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have hh : (B.card:ℝ)≠0 := by exact_mod_cast hB.card_ne_zero
    exact mul_inv_cancel₀ hh
  refine ⟨J,?_ ,?_⟩
  · exact (convex_convexHull ℝ _).sum_mem (fun _ _=>hC.le) hsum
      (fun p _=>subset_convexHull ℝ _ ⟨p,p.2,rfl⟩)
  · intro a ha
    obtain ⟨p,hp,hp'⟩ : ∃ p∈A, 0<pair25 a (featXYZ p) := by
      simpa [U] using hA ha
    have hsumpos : 0 < ∑ p∈B, c*pair25 a (featXYZ p) :=
      Finset.sum_pos' (fun p _=>mul_nonneg hC.le (ha.2 p p.2))
        ⟨p,Finset.mem_insert_of_mem hp,mul_pos hC hp'⟩
    change 0 < (pairLinear a) J
    dsimp [J]
    simp_rw [map_sum,map_smul,smul_eq_mul]
    exact hsumpos

theorem positive_on_unitCert_iff {m : V25} :
    (∀ a∈unitCert,0≤pair25 a m) ↔ ∀ a,nonnegCert a→0≤pair25 a m := by
  constructor
  · intro H a ha
    by_cases ha0 : a=0
    · simp [ha0,pair25]
    let b := ‖a‖⁻¹ • a
    have hn : 0<‖a‖ := norm_pos_iff.mpr ha0
    have hinv : 0<‖a‖⁻¹ := inv_pos.mpr hn
    have hscale (x : V25) : pair25 b x=‖a‖⁻¹*pair25 a x := by
      unfold pair25 b
      simp [Finset.mul_sum,mul_assoc]
    have hb : b∈unitCert := by
      refine ⟨?_,fun p hp=>?_⟩
      · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos hinv,inv_mul_cancel₀ hn.ne']
      · rw [hscale]
        exact mul_nonneg hinv.le (ha p hp)
    have h := H b hb
    rw [hscale] at h
    exact nonneg_of_mul_nonneg_right h hinv
  · exact fun h a ha=>h a ha.2

theorem moment_move_inward {L D J : V25} (hL : L∈moments) (hD : D 0=0) (hJ : J∈moments)
    (hj : ∀ a∈unitCert,0<pair25 a J)
    (hd : ∀ a∈unitCert,pair25 a L=0→0≤pair25 a D) (ε : ℝ) (he : 0<ε) :
    ∃ e : ℝ, e>0 ∧ ∀ η : ℝ, 0<η → η<e → L+η • (D+ε • (J-L)) ∈ moments := by
  let d := D+ε • (J-L)
  have key (a : V25) : pair25 a d=pair25 a D+ε*(pair25 a J-pair25 a L) := by
    change pairLinear a d=_
    simp only [d,map_add,map_sub,map_smul,smul_eq_mul]
    rfl
  obtain ⟨e,he',hs⟩ := compact_support_strict compact_unitCert (fun a=>pair25 a L)
    (fun a=>pair25 a d) (pair_left_continuous L) (pair_left_continuous d)
    (fun a ha=>(moment_iff_positive (mass_moment hL)).mp hL a ha.2)
    (fun a ha hz=>by
      change 0<pair25 a d
      change pair25 a L=0 at hz
      rw [key,hz,sub_zero]
      exact add_pos_of_nonneg_of_pos (hd a ha hz) (mul_pos he (hj a ha)))
  refine ⟨e,he',fun η hη hη' =>?_⟩
  have hMass : (L+η • d) 0=1 := by
    simp [d,hD,mass_moment hJ,mass_moment hL]
  apply (moment_iff_positive hMass).mpr
  apply positive_on_unitCert_iff.mp
  intro a ha
  have h := hs η hη hη' a ha
  change 0 ≤ pairLinear a (L+η • d)
  rw [map_add,map_smul,smul_eq_mul]
  exact h

#print axioms actual_strict_reference
#print axioms moment_move_inward
end CDBipartite
