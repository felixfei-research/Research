import RK10
open scoped BigOperators InnerProductSpace
namespace RK10
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem energy_stable_actual_stages (t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hcfl : h*L ≤ 1/2048)
    (hdiss : ∀ i, ⟪Y t h u f i, K t h u f i⟫_ℝ ≤ 0)
    (hlip : ∀ g : G, ‖f (t+c (corr g)*h) (Y t h u f (corr g)) - f (t+c (corr g)*h) (Y t h u f (seed g))‖ ≤ L * ‖Y t h u f (corr g)-Y t h u f (seed g)‖) :
    ‖step t h u f‖ ≤ ‖u‖ := by
  classical
  let k := K t h u f
  let v : G → E := fun g => k (seed g)
  let z := res v
  let d : I → E := fun i => k i - lift v i
  let s := ∑ g, ‖z g‖^2
  let V := Real.sqrt s
  have hs : 0 ≤ s := Finset.sum_nonneg fun g _ => sq_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hV2 : V^2 = s := Real.sq_sqrt hs
  have hz (i : I) : ‖lift z i‖ ≤ V := by
    have hn : ‖z (group i)‖^2 ≤ s :=
      Finset.single_le_sum (f := fun g => ‖z g‖^2) (fun g _ => sq_nonneg _) (Finset.mem_univ _)
    change ‖z (group i)‖ ≤ V
    nlinarith [norm_nonneg (z (group i))]
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset I) (fun i => ‖d i‖) Finset.univ_nonempty
  let er := ‖d i₀‖
  have he : 0 ≤ er := norm_nonneg _
  have hd (i : I) : ‖d i‖ ≤ er := hi₀ i (Finset.mem_univ _)
  have heq (i : I) :
      k i - affine (avg v) (slope v) i = lift z i + d i := by
    simp only [affine, d, lift, z, res, cx]
    abel
  have hcent (i : I) : ‖k i - affine (avg v) (slope v) i‖ ≤ V+er := by
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hz i) (hd i))
  have hstate (g : G) : ‖Y t h u f (corr g) - Y t h u f (seed g)‖ ≤ h*(23*(V+er)) := by
    rw [rowDiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    apply mul_le_mul_of_nonneg_left _ hh
    change ‖applyRow (delta g) k‖ ≤ _
    rw [← ctr_row (delta g) k (avg v) (slope v) (delta_sum g) (delta_xsum g)]
    exact (row_bound hcent).trans (mul_le_mul_of_nonneg_right (delta_bound g) (add_nonneg hV he))
  have hsmall (i : I) : ‖d i‖ ≤ L*(h*(23*(V+er))) := by
    refine Fin.addCases (m := 5) (n := 5)
      (motive := fun i => ‖d i‖ ≤ L*(h*(23*(V+er)))) ?_ ?_ i
    · intro g
      change ‖d (seed g)‖ ≤ _
      have hh' : 0 ≤ L*(h*(23*(V+er))) :=
        mul_nonneg hL (mul_nonneg hh (mul_nonneg (by norm_num) (add_nonneg hV he)))
      simpa [d, lift, v] using hh'
    · intro g
      change ‖d (corr g)‖ ≤ _
      simp only [d, lift, group_corr, v, k, K]
      rw [same_time g]
      exact (hlip g).trans (mul_le_mul_of_nonneg_left (hstate g) hL)
  have hb : er ≤ V/88 := cfl_penalty h L V er hV he hcfl (hsmall i₀)
  have hq := bq_lower (lift z) d V er hV he hz hd
  simp_rw [← heq] at hq
  rw [bq_center, bq_ideal v] at hq
  change s - 11*(2*V*er+er^2) ≤ Bq m k k at hq
  have hgram : 0 ≤ Bq m k k := penalty_nonneg _ V er hV he hb (hV2.symm ▸ hq)
  have hm : (∑ i, b i * ⟪u + h • ∑ j, a i j • k j, k i⟫_ℝ) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [← stage]
    exact mul_nonpos_of_nonneg_of_nonpos (b_nonneg i) (hdiss i)
  change ‖u + h • ∑ i, b i • k i‖ ≤ ‖u‖
  have hE := energy u h k
  change _ = _ - h^2 * Bq m k k at hE
  exact squared_to_norm _ _ h _ _ (norm_nonneg _) (norm_nonneg _) hh hm hgram hE

end
end RK10
#print axioms RK10.energy_stable_actual_stages
