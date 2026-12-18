import EndoGlobalExterior
import EndoJordanHausdorff
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

def fullBoundaryTube (U : Set Plane) (ε : ℝ) : Set Plane :=
  {x | ∃ y∈frontier U, euclidDistance x y<ε}

theorem euclidDistance_lp2 (x y : Plane) :
    dist ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm x)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm y) = euclidDistance x y := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [euclidDistance,Real.dist_eq,sq_abs]

theorem fullTube_inter_open_eq (U : Set Plane) (hU : IsOpen U) (ε : ℝ) :
    U ∩ fullBoundaryTube U ε = innerTube U ε := by
  ext x
  constructor
  · rintro ⟨hx,y,hy,h⟩
    rw [hU.frontier_eq] at hy
    exact ⟨hx,y,hy.2,h⟩
  · rintro ⟨hx,y,hy,h⟩
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
    let V := e '' U
    letI : FiniteDimensional ℝ (WithLp 2 Plane) :=
      FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
    have hx' : e x∈V := mem_image_of_mem _ hx
    have hy' : e y∉V := by
      rintro ⟨z,hz,eq⟩
      exact hy (e.injective eq ▸ hz)
    have hV : V≠univ := fun H => hy' (H.symm ▸ mem_univ (e y))
    obtain ⟨z,hz,hz'⟩ := exists_mem_frontier_infDist_compl_eq_dist hx' hV
    have hgeom : z∈e '' frontier U := by
      change z∈e.toHomeomorph '' frontier U
      rw [e.toHomeomorph.image_frontier]
      exact hz
    obtain ⟨p,hp,rfl⟩ := hgeom
    have hh := infDist_le_dist_of_mem (x:=e x) (show e y∈Vᶜ from hy')
    rw [hz',euclidDistance_lp2,euclidDistance_lp2] at hh
    exact ⟨hx,p,hp,hh.trans_lt h⟩

theorem actual_frontier_volume_zero {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    volume (frontier (assembledDomain D q A)) = 0 := by
  apply measure_mono_null (actual_boundary_in_edges hD hD₂ q hq A)
  apply measure_union_null (measure_singleton _)
  apply measure_iUnion_null
  intro n
  have H (x y w h : ℝ) : volume (frontier (rect x y w h)) = 0 := by
    rw [(isClosed_rect x y w h).frontier_eq]
    exact closed_rect_boundary_null _ _ _ _
  apply measure_union_null _ (H _ _ _ _)
  apply measure_union_null _ (measure_iUnion_null (fun _ => H _ _ _ _))
  exact measure_union_null (measure_iUnion_null (fun _ => measure_iUnion_null (fun _ => H _ _ _ _)))
    (measure_iUnion_null (fun _ => measure_iUnion_null (fun _ => H _ _ _ _)))

theorem fullTube_compare {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (ε : ℝ) :
    volume (innerTube (assembledDomain D q A) ε) ≤ volume (fullBoundaryTube (assembledDomain D q A) ε) ∧
    volume (fullBoundaryTube (assembledDomain D q A) ε) ≤
      volume (innerTube (assembledDomain D q A) ε) + volume (outerNeighbourhood D q A ε) := by
  let U := assembledDomain D q A
  have EQ := fullTube_inter_open_eq U isOpen_interior ε
  refine ⟨by rw [← EQ]; exact measure_mono inter_subset_right,?_⟩
  have H : fullBoundaryTube U ε ⊆ (innerTube U ε ∪ outerNeighbourhood D q A ε) ∪ frontier U := by
    intro x hx
    by_cases h : x∈U
    · exact Or.inl (Or.inl (EQ ▸ ⟨h,hx⟩))
    · by_cases h' : x∈assembledClosed D q A
      · right
        rw [actual_boundary_eq_removed_interior hD hD₂ q hq A]
        exact ⟨h',h⟩
      · left; right
        obtain ⟨y,hy,hd⟩ := hx
        rw [actual_boundary_eq_removed_interior hD hD₂ q hq A] at hy
        exact ⟨h',y,hy.1,hd⟩
  refine ((measure_mono H).trans ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))).trans ?_
  rw [actual_frontier_volume_zero hD hD₂ q hq A,add_zero]

theorem actual_full_boundary_tube_limit {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    Tendsto (fun ε : ℝ => ε^(D-2)*(volume (fullBoundaryTube (assembledDomain D q A) ε)).toReal)
      (𝓝[>] 0) (𝓝 (tubeLimitConstant D)) := by
  let ρ := (3-D)/2
  have hρ₀ : 0≤ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ<1 := by dsimp [ρ]; linarith
  have hdρ : 0<D-2+ρ := by dsimp [ρ]; linarith
  let C := 3*(totalSpan D q+2)+8*rowPerimSum D q
  let B := 84*(∑' n, (rows q n:ℝ)^2*radius D q n*(gap D q n)^(1-ρ))
  have hc : 0≤C := by
    have H := span_nonneg D q
    have H' := rowPerimSum_nonneg D q
    dsimp [C]
    linarith
  have hb : 0≤B := mul_nonneg (by norm_num) (tsum_nonneg (fun n => mul_nonneg
      (mul_nonneg (sq_nonneg _) (radius_pos _ _ _).le) (Real.rpow_nonneg (gap_pos _ _ _).le _)))
  let F := fun ε : ℝ => ε^(D-2)*(volume (fullBoundaryTube (assembledDomain D q A) ε)).toReal
  let G := fun ε : ℝ => ε^(D-2)*(volume (innerTube (assembledDomain D q A) ε)).toReal
  have HG : Tendsto G (𝓝[>] 0) (𝓝 (tubeLimitConstant D)) :=
    actual_joined_inner_tube_limit hD hD₂ q hq A
  have hPow (r : ℝ) (hr : 0<r) (c : ℝ) :
      Tendsto (fun ε : ℝ => ε^r*c) (𝓝[>] 0) (𝓝 0) := by
    have H := ((Real.continuous_rpow_const hr.le).continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>](0:ℝ)≤𝓝 0)
    simpa [Real.zero_rpow hr.ne'] using H.mul_const c
  have err : Tendsto (fun ε : ℝ => ε^(D-1)*C+ε^(D-2+ρ)*B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using (hPow (D-1) (by linarith) C).add (hPow _ hdρ B)
  have HD : Tendsto (fun ε => F ε-G ε) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ err
    have he₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε≤1 :=
      nhdsWithin_le_nhds (ge_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [self_mem_nhdsWithin,he₁] with ε (he : 0<ε) he₁
    have H := fullTube_compare hD hD₂ q hq A ε
    have E := actual_exterior_volume_bound hD hD₂ q hq A hρ₀ hρ₁ he he₁
    have eB : ε*(3*(totalSpan D q+2)+8*rowPerimSum D q) +
        84*ε^ρ*(∑' n, (rows q n:ℝ)^2*radius D q n*(gap D q n)^(1-ρ)) =
        ε*C+ε^ρ*B := by unfold B C; ring
    rw [eB] at E
    let u := volume (innerTube (assembledDomain D q A) ε)
    let f := volume (fullBoundaryTube (assembledDomain D q A) ε)
    have hu : u≠⊤ := ne_top_of_le_ne_top (actual_body_compact hD hD₂ q hq A).measure_ne_top
      (measure_mono (fun _ hz => interior_subset hz.1))
    have H' : f ≤ u+ENNReal.ofReal (ε*C+ε^ρ*B) := H.2.trans (add_le_add_left E _)
    have huE : u+ENNReal.ofReal (ε*C+ε^ρ*B)≠⊤ := ENNReal.add_ne_top.mpr ⟨hu,ENNReal.ofReal_ne_top⟩
    have hf : f≠⊤ := ne_top_of_le_ne_top huE H'
    have huF := (ENNReal.toReal_le_toReal hu hf).mpr H.1
    have hReal := (ENNReal.toReal_le_toReal hf huE).mpr H'
    rw [ENNReal.toReal_add hu ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal
      (add_nonneg (mul_nonneg he.le hc) (mul_nonneg (Real.rpow_nonneg he.le _) hb))] at hReal
    have hh : 0≤ ε^(D-2)*(f.toReal-u.toReal) :=
      mul_nonneg (Real.rpow_nonneg he.le _) (sub_nonneg.mpr huF)
    change ‖ε^(D-2)*f.toReal-ε^(D-2)*u.toReal‖ ≤ _
    rw [← mul_sub,Real.norm_eq_abs,abs_of_nonneg hh]
    calc
      _ ≤ ε^(D-2)*(ε*C+ε^ρ*B) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg he.le _)
      _ = _ := by
        rw [mul_add,← mul_assoc,← mul_assoc,← Real.rpow_add_one he.ne',← Real.rpow_add he]
        rw [show D-2+1=D-1 by ring]
  simpa only [sub_add_cancel,zero_add] using HD.add HG

#print axioms actual_full_boundary_tube_limit
end EndoJordan
