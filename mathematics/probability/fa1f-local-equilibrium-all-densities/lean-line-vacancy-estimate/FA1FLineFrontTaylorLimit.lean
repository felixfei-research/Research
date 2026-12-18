import FA1FLineTaylorControl
import FA1FMarkedSemigroup
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront

lemma finite_line_coefficient_norm {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : LayoutObs) {m : ℕ} (hf : DependsOn f (lineBox m)) (N k : ℕ) (x : Layout) :
    |(((physicalSiteGenerator (lineBox N) q)^k) f) x| ≤
      ‖f‖*(4*(m+k:ℝ)+2)^k := by
  by_cases H : m+k≤N
  · rw [line_power_finite_agrees q m N f hf k H]
    have W : |linePower q m f k x|≤‖linePower q m f k‖ := by
      simpa only [Real.norm_eq_abs] using (linePower q m f k).norm_coe_le_norm x
    exact W.trans (linePower_norm_bound hq hQ m k f)
  · have HN : (N:ℝ)≤m+k := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge H))
    let G := physicalSiteGenerator (lineBox N) q
    have B : ‖G‖≤4*(m+k:ℝ)+2 := (physicalLineGen_norm N hq hQ).trans (by linarith)
    have E := ((G^k).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((norm_pow_le G k).trans (pow_le_pow_left₀ (norm_nonneg G) B k))
        (norm_nonneg f))
    have W : |((G^k) f) x|≤‖(G^k) f‖ := by
      simpa only [Real.norm_eq_abs] using ((G^k) f).norm_coe_le_norm x
    exact W.trans (E.trans_eq (by ring))

lemma finite_marked_coefficient_norm {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : LayoutObs) {m : ℕ} (hf : DependsOn f (lineBox m)) (N k : ℕ)
    (u : FiniteState N) (w : ℤ) :
    |(((fullMarkedGen N q)^k) (lineInFiniteFront f N)) (u,w)| ≤
      ‖f‖*(4*m+2*(w.natAbs:ℝ)+4*k+4)^k := by
  let D : ℝ := 4*m+2*(w.natAbs:ℝ)+4*k+4
  have hD : 0≤D := by unfold D; positivity
  by_cases H : w.natAbs+m+2*k+1≤N
  · rw [fullMarkedGen_line_power_exact q m N f hf k u w H,lineInFiniteFront_apply]
    have W : |linePower q m f k (absoluteLayout w (extendState N u))|≤‖linePower q m f k‖ := by
      simpa only [Real.norm_eq_abs] using ((linePower q m f k).norm_coe_le_norm
        (absoluteLayout w (extendState N u)))
    refine (W.trans (linePower_norm_bound hq hQ m k f)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
    exact pow_le_pow_left₀ (by positivity) (by have HN : (0:ℝ)≤(w.natAbs:ℝ) := Nat.cast_nonneg _; linarith only [HN]) _
  · have HN : (N:ℝ)≤(w.natAbs:ℝ)+m+2*k+1 := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge H))
    let G := fullMarkedGen N q
    let g := lineInFiniteFront f N
    have B : ‖G‖≤D := (fullMarkedGen_norm N hq hQ).trans
      (by unfold D; have H' : 0≤(m:ℝ) := Nat.cast_nonneg _; linarith only [HN,H'])
    have Hg : ‖g‖≤‖f‖ := sampleMarkedFamily_norm_le _ _ _ _
    have E := ((G^k).le_opNorm g).trans
      (mul_le_mul ((norm_pow_le G k).trans (pow_le_pow_left₀ (norm_nonneg G) B k)) Hg
        (norm_nonneg g) (pow_nonneg hD _))
    have W : |((G^k) g) (u,w)|≤‖(G^k) g‖ := by
      simpa only [Real.norm_eq_abs] using ((G^k) g).norm_coe_le_norm (u,w)
    exact (W.trans E).trans_eq (by ring)

lemma line_limit_series_small {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (ht' : t<Real.exp (-4))
    (f : LayoutObs) {m : ℕ} (hf : DependsOn f (lineBox m)) (x : Layout) :
    lineLimit q t f x =
      ∑' k : ℕ, t^k/(k.factorial:ℝ)*(linePower q m f k x) := by
  let E : LayoutObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  let a (N k : ℕ) := t^k/(k.factorial:ℝ)*(((physicalSiteGenerator (lineBox N) q)^k) f x)
  let b (k : ℕ) := t^k/(k.factorial:ℝ)*(linePower q m f k x)
  have H (k : ℕ) : Tendsto (fun N=>a N k) atTop (𝓝 (b k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (m+k)] with N hN
    simp only [a,b,line_power_finite_agrees q m N f hf k hN]
  have T := tendsto_tsum_of_dominated_convergence (f:=a) (g:=b)
    (expMajorant_summable (C:=‖f‖) (D:=4*(m:ℝ)+2) ht ht') H
    (Eventually.of_forall fun N k=>expMajorant_term (norm_nonneg f) ht (by positivity) k
      ((finite_line_coefficient_norm hq hQ f hf N k x).trans_eq (by ring_nf)))
  have T' (N : ℕ) : (∑' k,a N k)=lineBoxOperator N q t f x :=
    (evalExp_eq_tsum_scalar (physicalSiteGenerator (lineBox N) q) t f E).symm
  have U := ((BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto _).comp
    (lineLimit_tendsto hq hQ ht f)
  exact tendsto_nhds_unique U (T.congr T')

theorem line_marked_intertwining_small {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ht' : t<Real.exp (-4)) (f : LayoutObs) {m : ℕ} (hf : DependsOn f (lineBox m))
    (w : ℤ) (ξ : State) :
    applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily f) t w ξ =
      lineLimit q t f (absoluteLayout w ξ) := by
  let a (N k : ℕ) := t^k/(k.factorial:ℝ)*
    ((((fullMarkedGen N q)^k) (lineInFiniteFront f N)) (restrictState N ξ,w))
  let b (k : ℕ) := t^k/(k.factorial:ℝ)*(linePower q m f k (absoluteLayout w ξ))
  have H (k : ℕ) : Tendsto (fun N=>a N k) atTop (𝓝 (b k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (w.natAbs+m+2*k+1)] with N hN
    dsimp only [a,b]
    rw [fullMarkedGen_line_power_exact q m N f hf k _ _ hN,lineInFiniteFront_apply]
    congr 1
    apply linePower_support q m f hf k
    intro j hj
    symm
    apply absoluteLayout_truncate_ge
    simp only [lineBox,Finset.mem_Icc] at hj
    omega
  have T := tendsto_tsum_of_dominated_convergence (f:=a) (g:=b)
    (expMajorant_summable (C:=‖f‖) (D:=4*(m:ℝ)+2*(w.natAbs:ℝ)+4) ht ht') H
    (Eventually.of_forall fun N k=>expMajorant_term (norm_nonneg f) ht (by positivity) k
      ((finite_marked_coefficient_norm hq hQ f hf N k (restrictState N ξ) w).trans_eq (by ring_nf)))
  have T' (N : ℕ) : (∑' k,a N k)=applyAttemptLaw (finiteInteriorTime N q) q (lineInFrontFamily f) t w ξ := by
    rw [finite_exact_attempt_general_test hq hQ N t ht (lineInFrontFamily f) (norm_nonneg f) (lineInFrontFamily_norm f)]
    exact (evalExp_eq_tsum_scalar (fullMarkedGen N q) t _
      (BoundedContinuousFunction.evalCLM ℝ (restrictState N ξ,w))).symm
  have U := ((BoundedContinuousFunction.continuous_eval_const (x:=ξ)).tendsto _).comp
    (attempt_law_finite_tendsto hq hQ (norm_nonneg f) (lineInFrontFamily f) (lineInFrontFamily_norm f) t ht w)
  rw [line_limit_series_small hq hQ ht ht' f hf]
  exact tendsto_nhds_unique U (T.congr T')

#print axioms line_marked_intertwining_small
end FA1FLine
