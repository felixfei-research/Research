import RubinsteinDukeOccupancyGap

open Finset
open scoped BigOperators
namespace RubinsteinDuke

theorem centered_subset_positive_eigenvalue_lower (n : ℕ) (d b : ℝ) (hd : 0 ≤ d) (hb : 0 < b)
    (c : Finset (Fin (n+1)) → ℝ) (hc : c ≠ 0)
    (heig : ∀ J, centeredKilledSubsetGenerator n d c J = -b*c J) :
    2/((n:ℝ)+2)^2 ≤ b := by
  classical
  have hcEmpty : c ∅ = 0 := by
    have h := heig ∅
    simp [centeredKilledSubsetGenerator] at h
    exact h.resolve_left hb.ne'
  have hposs : ∃ J, c J ≠ 0 := by
    by_contra! h
    apply hc
    funext J
    exact h J
  obtain ⟨J₀,hJ₀⟩ := hposs
  have hJ₀ne : J₀.Nonempty := by
    by_contra! h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    exact hJ₀ (he ▸ hcEmpty)
  let domain := Finset.univ.filter (fun J : Finset (Fin (n+1)) => J.Nonempty)
  let U := subsetBarrier n
  let ratio := fun J : Finset (Fin (n+1)) => |c J| / U J
  have hdomain : J₀ ∈ domain := by simp [domain,hJ₀ne]
  obtain ⟨J,hJ,hmax⟩ := Finset.exists_max_image domain ratio ⟨J₀,hdomain⟩
  have hJne : J.Nonempty := (Finset.mem_filter.mp hJ).2
  have hU : 0 < U J := subsetBarrier_pos n J hJne
  let R := ratio J
  have hR : 0 < R := (div_pos (abs_pos.mpr hJ₀) (subsetBarrier_pos n J₀ hJ₀ne)).trans_le
    (hmax J₀ hdomain)
  let e : ℝ := if 0 ≤ c J then 1 else -1
  have hcontact : e*c J = R*U J := by
    have h := show e*c J = |c J| by
      unfold e
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    rw [h]
    change |c J| = (|c J| / U J) * U J
    field_simp [hU.ne']
  have hle (K : Finset (Fin (n+1))) (hK : K.Nonempty) : e*c K ≤ R*U K := by
    have hKdomain : K ∈ domain := by simp [domain,hK]
    have hKratio : ratio K ≤ R := hmax K hKdomain
    have he : e*c K ≤ |c K| := by
      unfold e
      split_ifs <;> simp [le_abs_self, neg_le_abs]
    exact he.trans ((div_le_iff₀ (subsetBarrier_pos n K hK)).mp hKratio)
  have hbulk : e * (∑ i : Fin n, (c (J.map (Equiv.swap i.castSucc i.succ).toEmbedding) - c J)) ≤
      R * (∑ i : Fin n, (U (J.map (Equiv.swap i.castSucc i.succ).toEmbedding) - U J)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hm : (J.map (Equiv.swap i.castSucc i.succ).toEmbedding).Nonempty := hJne.map
    rw [mul_sub,mul_sub,hcontact]
    exact sub_le_sub_right (hle _ hm) _
  have hend (i : Fin (n+1)) :
      e*(if i ∈ J then -(2*d+1)*c J else 0) =
      R*(if i ∈ J then -(2*d+1)*U J else 0) := by
    by_cases hi : i ∈ J
    · rw [if_pos hi,if_pos hi]
      calc
        _ = -(2*d+1)*(e*c J) := by ring
        _ = _ := by rw [hcontact]; ring
    · simp [hi]
  have hcomp : e * centeredKilledSubsetGenerator n d c J ≤
      R * centeredKilledSubsetGenerator n d U J := by
    unfold centeredKilledSubsetGenerator
    rw [mul_add,mul_add,mul_add,mul_add,hend 0,hend (Fin.last n)]
    exact add_le_add (add_le_add hbulk le_rfl) le_rfl
  have hsuper := subsetBarrier_killed n d hd J
  have hh := hcomp.trans (mul_le_mul_of_nonneg_left hsuper hR.le)
  rw [heig] at hh
  have hh' : -b*(R*U J) ≤ -(2/((n:ℝ)+2)^2)*(R*U J) := by
    calc
      _ = e*(-b*c J) := by rw [← hcontact]; ring
      _ ≤ R*(-(2/((n:ℝ)+2)^2)*U J) := hh
      _ = _ := by ring
  exact neg_le_neg_iff.mp ((mul_le_mul_iff_left₀ (mul_pos hR hU)).mp hh')

theorem actual_occupancy_positive_eigenvalue_lower (n : ℕ) (d b : ℝ) (hd : 0 ≤ d) (hb : 0 < b)
    (F : Finset (Fin (n+1)) → ℝ) (hF : F ≠ 0)
    (heig : ∀ S, actualOccupancyGenerator n d F S = -b*F S) :
    2/((n:ℝ)+2)^2 ≤ b := by
  obtain ⟨c,hc⟩ := occLift_surjective (ι:=Fin (n+1)) (occDensity d) F
  have hcnz : c ≠ 0 := by
    intro hcz
    rw [hcz,map_zero] at hc
    exact hF hc.symm
  have hceig : centeredKilledSubsetGenerator n d c = (-b) • c := by
    apply occLift_injective (occDensity d)
    rw [map_smul,hc]
    funext S
    rw [← actual_occupancy_centered_subset_intertwining n d hd c S,hc,heig]
    rfl
  exact centered_subset_positive_eigenvalue_lower n d b hd hb c hcnz (fun J => congrFun hceig J)

def unmarkedState {ι : Type*} [DecidableEq ι] (S : Finset ι) : ValidMarks ι 0 :=
  ⟨(S,∅),Finset.empty_subset _,Finset.card_empty⟩

theorem unmarkedState_surjective {ι : Type*} [DecidableEq ι] :
    Function.Surjective (unmarkedState (ι:=ι)) := by
  intro p
  refine ⟨p.val.1,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact (Finset.card_eq_zero.mp p.property.2).symm

theorem unmarkedState_edge_map {ι : Type*} [DecidableEq ι] (i j : ι) (S : Finset ι) :
    edgeMarkEquiv i j (unmarkedState S) = unmarkedState (S.map (Equiv.swap i j).toEmbedding) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · simp [edgeMarkEquiv,markPerm,unmarkedState]

theorem inactive_occupancy_swap {ι : Type*} [DecidableEq ι] (i j : ι) (S : Finset ι)
    (h : ¬activeEdge i j S) :
    S.map (Equiv.swap i j).toEmbedding = S := by
  have hij : i ∈ S ↔ j ∈ S := by
    unfold activeEdge at h
    tauto
  ext r
  by_cases hi : r=i
  · subst r
    simp [Finset.mem_map_equiv,hij]
  · by_cases hj : r=j
    · subst r
      simp [Finset.mem_map_equiv,hij]
    · simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem actual_occupancy_is_degree_zero (n : ℕ) (d : ℝ)
    (v : ValidMarks (Fin (n+1)) 0 → ℝ) (S : Finset (Fin (n+1))) :
    validMarkedGenerator n 0 d v (unmarkedState S) =
      actualOccupancyGenerator n d (fun T => v (unmarkedState T)) S := by
  have hEdge (i j : Fin (n+1)) :
      markedEdge i j (extendValid v) S ∅ =
        occEdge i j (fun T => v (unmarkedState T)) S := by
    change markedEdge i j (extendValid v) (unmarkedState S).val.1 (unmarkedState S).val.2 = _
    rw [actual_edge_on_valid]
    unfold jumpTerm
    rw [unmarkedState_edge_map]
    by_cases h : activeEdge i j S
    · simp [edgeRate,unmarkedState,h,occEdge]
    · simp [edgeRate,unmarkedState,h,occEdge,inactive_occupancy_swap i j S h]
  have hEnd (i : Fin (n+1)) :
      markedEnd d i (extendValid v) S ∅ =
        occEnd d i (fun T => v (unmarkedState T)) S := by
    change markedEnd d i (extendValid v) (unmarkedState S).val.1 (unmarkedState S).val.2 = _
    rw [actual_end_on_valid]
    have he : endMarkEquiv i (unmarkedState S) = unmarkedState (if i ∈ S then S.erase i else insert i S) := by
      apply Subtype.ext
      simp [endMarkEquiv,endToggle,unmarkedState]
      split_ifs <;> rfl
    unfold jumpTerm
    rw [he]
    by_cases h : i ∈ S <;> simp [endRate,endKill,unmarkedState,occEnd,h]
  change markedKilledGenerator n d (extendValid v) S ∅ = _
  simp only [markedKilledGenerator,actualOccupancyGenerator,hEdge,hEnd]

theorem actual_degree_zero_positive_eigenvalue_lower (n : ℕ) (d b : ℝ)
    (hd : 0 ≤ d) (hb : 0 < b) (heig : ValidMarkedEigenvalue n 0 d b) :
    2/((n:ℝ)+2)^2 ≤ b := by
  obtain ⟨v,hv,hve⟩ := heig
  let F := fun S => v (unmarkedState S)
  have hnz : F ≠ 0 := by
    intro he
    apply hv
    funext p
    obtain ⟨S,rfl⟩ := unmarkedState_surjective p
    exact congrFun he S
  apply actual_occupancy_positive_eigenvalue_lower n d b hd hb F hnz
  intro S
  rw [← actual_occupancy_is_degree_zero]
  exact hve (unmarkedState S)

/-- The actual attained degree-zero gap has a uniform lower bound on the diffusive scale.
When the independently attained one-mark gap is no larger than that explicit
bound, the actual full signed gap equals the one-mark gap. -/
theorem actual_finite_signed_gap_with_occupancy_bound (n : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ occ one : ℝ, 2/((n:ℝ)+2)^2 ≤ occ ∧ 0 < one ∧
      ValidMarkedEigenvalue n 0 d occ ∧ ValidMarkedEigenvalue n 1 d one ∧
      (∀ c, 0 < c → ValidMarkedEigenvalue n 0 d c → occ ≤ c) ∧
      (∀ c, ValidMarkedEigenvalue n 1 d c → one ≤ c) ∧
      0 < min occ one ∧
      (∃ F : SignedState (Fin (n+1)) → ℝ, (∃ x,F x ≠ 0) ∧
        ∀ x, signedGenerator n d F x = -(min occ one) * F x) ∧
      (∀ b : ℝ, 0 < b → (∃ F : SignedState (Fin (n+1)) → ℝ, (∃ x,F x ≠ 0) ∧
        ∀ x, signedGenerator n d F x = -b * F x) → min occ one ≤ b) ∧
      (one ≤ 2/((n:ℝ)+2)^2 → min occ one = one) := by
  obtain ⟨occ,one,ho,h1,hOcc,hOne,hOccMin,hOneMin,hMin,hEigen,hMinB⟩ :=
    actual_finite_signed_gap_unconditional n d hd
  have hLower := actual_degree_zero_positive_eigenvalue_lower n d occ hd.le ho hOcc
  exact ⟨occ,one,hLower,h1,hOcc,hOne,hOccMin,hOneMin,hMin,hEigen,hMinB,
    fun h => min_eq_right (h.trans hLower)⟩

end RubinsteinDuke

#print axioms RubinsteinDuke.centered_subset_positive_eigenvalue_lower
#print axioms RubinsteinDuke.actual_occupancy_positive_eigenvalue_lower
#print axioms RubinsteinDuke.actual_occupancy_is_degree_zero
#print axioms RubinsteinDuke.actual_degree_zero_positive_eigenvalue_lower
#print axioms RubinsteinDuke.actual_finite_signed_gap_with_occupancy_bound
