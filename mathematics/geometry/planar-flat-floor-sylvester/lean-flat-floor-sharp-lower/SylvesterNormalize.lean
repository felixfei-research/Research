import SylvesterMassScale

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def scaleY (d : ℝ) (hd : d ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1,d*p.2)
  invFun p := (p.1,p.2/d)
  left_inv := by
    intro p
    apply Prod.ext
    · rfl
    · change d*p.2/d=p.2; field_simp
  right_inv := by
    intro p
    apply Prod.ext
    · rfl
    · exact div_mul_cancel₀ _ hd |> (fun h => by simpa [mul_comm] using h)
  map_add' := by
    intro p q
    apply Prod.ext
    · rfl
    · change d*(p.2+q.2)=d*p.2+d*q.2; ring
  map_smul' := by
    intro r p
    apply Prod.ext
    · rfl
    · change d*(r*p.2)=r*(d*p.2); ring

theorem scaleY_det (d : ℝ) (hd : d ≠ 0) : LinearMap.det (scaleY d hd).toLinearMap = d := by
  have E : (scaleY d hd).toLinearMap =
      LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (LinearMap.mulLeft ℝ d) := by ext p <;> rfl
  rw [E,LinearMap.det_prodMap]
  simp [LinearMap.det_mulLeft]

theorem volume_normalize_horizontal (K : Set Plane) (hp : volume K ≠ 0) (hf : volume K ≠ ⊤) :
    let d := ((volume K).toReal)⁻¹
    let e := (scaleY d (inv_ne_zero (ENNReal.toReal_pos hp hf).ne')).toAffineEquiv
    volume (e '' K) = 1 := by
  intro d e
  have hd : 0 < d := inv_pos.mpr (ENNReal.toReal_pos hp hf)
  let f := (affineHomeo e).toMeasurableEquiv
  have h := congrArg (fun (μ : Measure Plane) => μ (f '' K)) (affine_map_volume e)
  change (Measure.map f volume) (f '' K) =
    (ENNReal.ofReal |(LinearMap.det (scaleY d hd.ne').toLinearMap)⁻¹| • (volume : Measure Plane)) (f '' K) at h
  rw [MeasurableEquiv.map_apply,MeasurableEquiv.preimage_image,Measure.smul_apply,smul_eq_mul,scaleY_det,
    abs_of_pos (inv_pos.mpr hd)] at h
  have he : ENNReal.ofReal d⁻¹ = volume K := by dsimp [d]; rw [inv_inv, ENNReal.ofReal_toReal hf]
  rw [he] at h
  have hK : volume K * (volume (f '' K)) = volume K*1 := by simp [← h]
  have hE := congrArg (fun q : ℝ≥0∞ => (volume K)⁻¹*q) hK
  simpa [←mul_assoc,ENNReal.inv_mul_cancel hp hf] using hE

theorem normalize_horizontal_exists (K : Set Plane) (hc : IsCompact K) (hv : Convex ℝ K)
    (hKpos : volume K ≠ 0) (hKfin : volume K ≠ ⊤)
    (hUp : ∀ p ∈ K, 0 ≤ p.2) (hFloor : ∀ x, (x,0) ∈ K ↔ x ∈ Icc 0 1) :
    ∃ N : NormalBody, ∃ e : Plane ≃ᵃ[ℝ] Plane,
      N.carrier = e '' K ∧ e (0,0) = (0,0) ∧ e (1,0) = (1,0) ∧
      ∀ m, successProbability m K (0,0) (1,0) =
        successProbability m N.carrier (0,0) (1,0) := by
  let d := ((volume K).toReal)⁻¹
  have hd : 0 < d := inv_pos.mpr (ENNReal.toReal_pos hKpos hKfin)
  let e := (scaleY d hd.ne').toAffineEquiv
  have hA : e (0,0)=(0,0) := by change ((0:ℝ),d*0) = (0,0); simp
  have hB : e (1,0)=(1,0) := by change ((1:ℝ),d*0) = (1,0); simp
  have hvol : volume (e '' K) = 1 := volume_normalize_horizontal K hKpos hKfin
  have hcp := hc.image (affineHomeo e).continuous
  have hvc := hv.affine_image e.toAffineMap
  have hne : (e '' K).Nonempty := ⟨(0,0),⟨(0,0),(hFloor 0).mpr ⟨le_rfl,zero_le_one⟩,hA⟩⟩
  obtain ⟨p,hp,hmax⟩ := hcp.exists_isMaxOn hne continuous_snd.continuousOn
  have hpos (q : Plane) (hq : q ∈ e '' K) : 0 ≤ q.2 := by
    rcases hq with ⟨t,ht,rfl⟩
    exact mul_nonneg hd.le (hUp t ht)
  have hPH : 0 < p.2 := by
    by_contra! h
    have hsub : e '' K ⊆ {q : Plane | q.2=0} := fun q hq =>
      le_antisymm ((hmax hq).trans h) (hpos q hq)
    have hnone := measure_mono_null hsub (sameHeight_null (0,0))
    rw [hvol] at hnone
    exact one_ne_zero hnone
  have hFloor' (x : ℝ) : (x,0) ∈ e '' K ↔ x ∈ Icc 0 1 := by
    have he : e (x,0) = (x,0) := by change (x,d*0) = (x,0); simp
    rw [← he, e.injective.mem_set_image]
    exact hFloor x
  let N : NormalBody :=
    ⟨e '' K,p.2,hPH,hcp,hvc,hvol,fun q hq => ⟨hpos q hq,hmax hq⟩,hFloor',⟨p.1,by simpa using hp⟩⟩
  refine ⟨N,e,rfl,hA,hB,fun m => ?_⟩
  have h := affine_successProbability e m K hc.isClosed.measurableSet hKpos hKfin (0,0) (1,0)
  rw [hA,hB] at h
  exact h.symm

end SylvesterTriangle
