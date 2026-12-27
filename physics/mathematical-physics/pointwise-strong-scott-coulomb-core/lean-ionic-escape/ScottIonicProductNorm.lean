import ScottIonicProductGeometry

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d n s:ℕ}
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1800000

theorem tagged_product_compact (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:HasCompactSupport φ)(f:Space 3→ℂ)(hf:HasCompactSupport f):
    HasCompactSupport (taggedProductField e t φ f):=by
  obtain ⟨R,hR⟩:∃ R,tsupport φ⊆closedBall 0 R:=hφ.isBounded.subset_closedBall 0
  obtain ⟨S,hS⟩:∃ S,tsupport f⊆closedBall 0 S:=hf.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space (d+3)) (|R|+|S|))
  intro x hx
  have hφne:φ (physicalCoordinateSplit e x).1≠0:=by
    intro h;exact hx (by simp [taggedProductField,h])
  have hfne:f (physicalCoordinateSplit e x).2≠0:=by
    intro h;exact hx (by simp [taggedProductField,h])
  have hy:‖(physicalCoordinateSplit e x).1‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hR (subset_tsupport _ hφne)
  have hz:‖(physicalCoordinateSplit e x).2‖≤S:=by simpa [mem_closedBall,dist_zero_right] using hS (subset_tsupport _ hfne)
  rw [mem_closedBall,dist_zero_right]
  have hn:=physical_coordinate_split_norm_sq e x
  have h1:‖(physicalCoordinateSplit e x).1‖^2≤|R|^2:=by
    gcongr
    exact hy.trans (le_abs_self _)
  have h2:‖(physicalCoordinateSplit e x).2‖^2≤|S|^2:=by
    gcongr
    exact hz.trans (le_abs_self _)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  nlinarith [mul_nonneg (abs_nonneg R) (abs_nonneg S)]

theorem tagged_product_mass (e:Fin (d+3)≃Fin d⊕Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f):
    ‖compactSmoothL2 (taggedProductField e t φ f) ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 0)
      (tagged_product_compact e t φ hφS f hfS)‖^2=
    ‖compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS‖^2 *
      ‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfS‖^2:=by
  unfold compactSmoothL2
  rw [l2_norm_sq_physical,l2_norm_sq_physical,l2_norm_sq_physical]
  simp_rw [tagged_product_norm_sq]
  let T:=physicalCoordinateSplit e
  let g:=fun p:Space d×Space 3=>‖φ p.1‖^2*‖f p.2‖^2
  change (∫ x,g (T x))=(∫ y,‖φ y‖^2)*(∫ z,‖f z‖^2)
  rw [(physical_coordinate_split_measure e).integral_comp T.measurableEmbedding g]
  exact integral_prod_mul (L:=ℝ) (fun y:Space d=>‖φ y‖^2) (fun z:Space 3=>‖f z‖^2)

theorem ionic_position_norm_le (idx:Fin d≃Fin n×Fin 3)(y:Space d)(j:Fin n):
    ‖(WithLp.toLp 2 (fun a:Fin 3=>y (idx.symm (j,a))):Space 3)‖≤‖y‖:=by
  classical
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  let F:=fun a:Fin 3=>idx.symm (j,a)
  have hi:Function.Injective F:=fun a b h=>congrArg Prod.snd (idx.symm.injective h)
  change (∑ a:Fin 3,y (F a)^2)≤∑ k:Fin d,y k^2
  calc
    _=∑ i∈Finset.univ.image F,y i^2:=(Finset.sum_image (fun a ha b hb h=>hi h)).symm
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>sq_nonneg _)

theorem tagged_product_disjoint_pointwise (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)(t:Fin s)
    (φ:Space d→SpinSpace n s)(f:Space 3→ℂ)(D:ℝ)
    (hφ:∀ y,φ y≠0→‖y‖≤D)(hf:∀ x,‖x‖≤D→f x=0)
    (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0≠0)(x:Space (d+3)):
    taggedProductField e t φ f x=0 ∨
      taggedProductField e t φ f (electronCoordinateExchange (tagProductIndex e idx) σ x)=0:=by
  by_cases hp:taggedProductField e t φ f x=0
  · exact Or.inl hp
  · apply Or.inr
    have hφne:φ (physicalCoordinateSplit e x).1≠0:=fun h=>hp (by simp [taggedProductField,h])
    have hpos (j:Fin n):‖electronPosition (tagProductIndex e idx) x j.succ‖≤D:=by
      rw [tag_product_position_succ]
      exact (ionic_position_norm_le idx _ j).trans (hφ _ hφne)
    obtain ⟨j,hj⟩:=Fin.exists_succ_eq.mpr hσ
    have he: (physicalCoordinateSplit e (electronCoordinateExchange (tagProductIndex e idx) σ x)).2=
        electronPosition (tagProductIndex e idx) x j.succ:=by
      rw [←tag_product_position_zero e idx,electron_position_exchange,←hj]
    unfold taggedProductField
    rw [he,hf _ (hpos j),zero_smul]

end
end ScottKinetic
#print axioms ScottKinetic.tagged_product_compact
#print axioms ScottKinetic.tagged_product_mass
#print axioms ScottKinetic.ionic_position_norm_le
#print axioms ScottKinetic.tagged_product_disjoint_pointwise
