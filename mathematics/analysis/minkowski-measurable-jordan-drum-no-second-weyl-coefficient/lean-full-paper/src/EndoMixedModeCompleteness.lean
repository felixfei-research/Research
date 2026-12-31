import EndoRawTrigModes
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000

def endoWeight (a b : ℝ) (xaxis : Bool) (z : ℝ×ℝ) : ℝ :=
  if xaxis then Real.sin (endoFrequency a 1*z.1) else Real.sin (endoFrequency b 1*z.2)
theorem endo_weight_cont (a b : ℝ) (xaxis : Bool) : Continuous (endoWeight a b xaxis) := by
  cases xaxis
  · change Continuous (fun z : ℝ×ℝ => Real.sin (endoFrequency b 1*z.2));fun_prop
  · change Continuous (fun z : ℝ×ℝ => Real.sin (endoFrequency a 1*z.1));fun_prop

theorem endo_weight_memLp {a b : ℝ} (axis : Bool) (u : EndoRectL2 a b) :
    MemLp (fun z => endoWeight a b axis z*u z) 2 (endoRectVolume a b) := by
  apply (Lp.memLp u).of_le_mul (c:=1) ((endo_weight_cont a b axis).aestronglyMeasurable.mul (Lp.memLp u).1)
  apply ae_of_all
  intro z
  change ‖endoWeight a b axis z*u z‖ ≤ 1*‖u z‖
  rw [norm_mul,one_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  cases axis <;> simp [endoWeight,Real.norm_eq_abs,Real.abs_sin_le_one]

def endoWeightedLp {a b : ℝ} (axis : Bool) (u : EndoRectL2 a b) : EndoRectL2 a b :=
  (endo_weight_memLp axis u).toLp (fun z => endoWeight a b axis z*u z)

theorem endo_weight_nonzero {a b : ℝ} (ha : 0<a) (hb : 0<b) (axis : Bool) :
    ∀ᵐ z ∂endoRectVolume a b, endoWeight a b axis z ≠ 0 := by
  have H : ∀ᵐ z ∂endoRectVolume a b,z ∈ endoRectInterior a b := by
    rw [endo_rect_measure_interior]
    exact ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  filter_upwards [H] with z hz
  have T (L x : ℝ) (hL : 0<L) (hx : x∈Ioo 0 L) : Real.sin (endoFrequency L 1*x) ≠ 0 := by
    have hp : 0<endoFrequency L 1 := by unfold endoFrequency; norm_num; positivity
    have hEnd : endoFrequency L 1*L=Real.pi := by unfold endoFrequency;norm_num;field_simp
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hx.1) (by rw [←hEnd];exact mul_lt_mul_of_pos_left hx.2 hp)).ne'
  cases axis
  · exact T b z.2 hb hz.2
  · exact T a z.1 ha hz.1

theorem endo_weighted_zero {a b : ℝ} (ha : 0<a) (hb : 0<b) (axis : Bool)
    (u : EndoRectL2 a b) (hu : endoWeightedLp axis u=0) : u=0 := by
  have H := (endo_weight_memLp axis u).coeFn_toLp
  change ((endoWeightedLp axis u : EndoRectL2 a b) : ℝ×ℝ→ℝ) =ᵐ[_] _ at H
  rw [hu] at H
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [H,Lp.coeFn_zero ℝ 2 (endoRectVolume a b),endo_weight_nonzero ha hb axis] with z hz h0 hW
  exact (mul_eq_zero.mp (by rw [←hz,h0]; rfl)).resolve_left hW

theorem endo_rawRect_xmix (a b : ℝ) (t : Bool) (k : ℤ×ℤ) (z : ℝ×ℝ) :
    endoRawRectMode a b false t k z * endoWeight a b true z =
      (endoRawRectMode a b true t (k.1+1,k.2) z-endoRawRectMode a b true t (k.1-1,k.2) z)/2 := by
  unfold endoRawRectMode endoWeight endoRawTrig
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [show endoFrequency a (k.1+1)*z.1 = endoFrequency a k.1*z.1+endoFrequency a 1*z.1 by
    simp only [endoFrequency,Int.cast_add];ring,
    show endoFrequency a (k.1-1)*z.1 = endoFrequency a k.1*z.1-endoFrequency a 1*z.1 by
    simp only [endoFrequency,Int.cast_sub];ring,Real.sin_add,Real.sin_sub]
  ring

theorem endo_rawRect_ymix (a b : ℝ) (s : Bool) (k : ℤ×ℤ) (z : ℝ×ℝ) :
    endoRawRectMode a b s false k z * endoWeight a b false z =
      (endoRawRectMode a b s true (k.1,k.2+1) z-endoRawRectMode a b s true (k.1,k.2-1) z)/2 := by
  unfold endoRawRectMode endoWeight endoRawTrig
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [show endoFrequency b (k.2+1)*z.2 = endoFrequency b k.2*z.2+endoFrequency b 1*z.2 by
    simp only [endoFrequency,Int.cast_add];ring,
    show endoFrequency b (k.2-1)*z.2 = endoFrequency b k.2*z.2-endoFrequency b 1*z.2 by
    simp only [endoFrequency,Int.cast_sub];ring,Real.sin_add,Real.sin_sub]
  ring

def endoTrigScale (a : ℝ) (s : Bool) (n : ℕ) : ℝ :=
    if s then (endoSinNorm a)⁻¹ else (endoCosNorm a n)⁻¹
def endoTrigIndex (s : Bool) (n : ℕ) : ℤ := if s then (n:ℤ)+1 else n

theorem endo_trig_scale_raw (a : ℝ) (s : Bool) (n : ℕ) (x : ℝ) :
    endoTrig a s n x = endoTrigScale a s n * endoRawTrig a s (endoTrigIndex s n) x := by
  cases s <;> rfl

theorem endo_raw_orthog_to_normalized {a b : ℝ} (s t : Bool) (u : EndoRectL2 a b)
    (H : ∀ k, endoRectPair (endoRawRectMode a b s t k) (endo_rawRectMode_cont a b s t k) u=0) :
    ∀ j, ⟪endoModeLp a b s t j,u⟫_ℝ=0 := by
  intro j
  let k := (endoTrigIndex s j.1,endoTrigIndex t j.2)
  let c := endoTrigScale a s j.1*endoTrigScale b t j.2
  have HE : endoModeLp a b s t j = c • (endo_rect_cont_memLp (endo_rawRectMode_cont a b s t k)).toLp (endoRawRectMode a b s t k) := by
    unfold endoModeLp
    rw [←MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    apply ae_of_all
    intro z
    simp only [endoRectMode,endoRawRectMode,Pi.smul_apply,smul_eq_mul,endo_trig_scale_raw,k,c]
    ring
  rw [HE,real_inner_smul_left]
  change c*endoRectPair (endoRawRectMode a b s t k) (endo_rawRectMode_cont a b s t k) u=0
  rw [H,mul_zero]

theorem endo_weighted_x_orthog {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (t : Bool) (u : EndoRectL2 a b)
    (H : ∀ k, ⟪endoModeLp a b true t k,u⟫_ℝ=0) :
    ∀ k, ⟪endoModeLp a b false t k,endoWeightedLp true u⟫_ℝ=0 := by
  apply endo_raw_orthog_to_normalized
  intro k
  rw [endo_rect_pair_integral]
  have Z1 := endo_rawMode_orthog ha hb true t u H (k.1+1,k.2)
  have Z2 := endo_rawMode_orthog ha hb true t u H (k.1-1,k.2)
  rw [endo_rect_pair_integral] at Z1 Z2
  have I1 : Integrable (fun z => endoRawRectMode a b true t (k.1+1,k.2) z*u z) (endoRectVolume a b) :=
    (endo_rect_cont_memLp (endo_rawRectMode_cont a b true t _)).integrable_mul (Lp.memLp u)
  have I2 : Integrable (fun z => endoRawRectMode a b true t (k.1-1,k.2) z*u z) (endoRectVolume a b) :=
    (endo_rect_cont_memLp (endo_rawRectMode_cont a b true t _)).integrable_mul (Lp.memLp u)
  trans ∫ z, (endoRawRectMode a b true t (k.1+1,k.2) z*u z -
      endoRawRectMode a b true t (k.1-1,k.2) z*u z)/2 ∂endoRectVolume a b
  · apply integral_congr_ae
    filter_upwards [(endo_weight_memLp true u).coeFn_toLp] with z hz
    change (endoWeightedLp true u) z = _ at hz
    rw [hz,←mul_assoc,endo_rawRect_xmix]
    ring
  · rw [integral_div,integral_sub I1 I2,Z1,Z2]
    norm_num

theorem endo_weighted_y_orthog {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (s : Bool) (u : EndoRectL2 a b)
    (H : ∀ k, ⟪endoModeLp a b s true k,u⟫_ℝ=0) :
    ∀ k, ⟪endoModeLp a b s false k,endoWeightedLp false u⟫_ℝ=0 := by
  apply endo_raw_orthog_to_normalized
  intro k
  rw [endo_rect_pair_integral]
  have Z1 := endo_rawMode_orthog ha hb s true u H (k.1,k.2+1)
  have Z2 := endo_rawMode_orthog ha hb s true u H (k.1,k.2-1)
  rw [endo_rect_pair_integral] at Z1 Z2
  have I1 : Integrable (fun z => endoRawRectMode a b s true (k.1,k.2+1) z*u z) (endoRectVolume a b) :=
    (endo_rect_cont_memLp (endo_rawRectMode_cont a b s true _)).integrable_mul (Lp.memLp u)
  have I2 : Integrable (fun z => endoRawRectMode a b s true (k.1,k.2-1) z*u z) (endoRectVolume a b) :=
    (endo_rect_cont_memLp (endo_rawRectMode_cont a b s true _)).integrable_mul (Lp.memLp u)
  trans ∫ z, (endoRawRectMode a b s true (k.1,k.2+1) z*u z -
      endoRawRectMode a b s true (k.1,k.2-1) z*u z)/2 ∂endoRectVolume a b
  · apply integral_congr_ae
    filter_upwards [(endo_weight_memLp false u).coeFn_toLp] with z hz
    change (endoWeightedLp false u) z = _ at hz
    rw [hz,←mul_assoc,endo_rawRect_ymix]
    ring
  · rw [integral_div,integral_sub I1 I2,Z1,Z2]
    norm_num

theorem endo_all_modes_unique {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool)
    (u : EndoRectL2 a b) (H : ∀ k, ⟪endoModeLp a b s t k,u⟫_ℝ=0) : u=0 := by
  cases s
  · cases t
    · exact endo_cos_modes_unique ha hb u H
    · exact endo_weighted_zero ha hb false u
         (endo_cos_modes_unique ha hb _ (endo_weighted_y_orthog ha hb false u H))
  · cases t
    · exact endo_weighted_zero ha hb true u
         (endo_cos_modes_unique ha hb _ (endo_weighted_x_orthog ha hb false u H))
    · have HX := endo_weighted_x_orthog ha hb true u H
      have HY := endo_weighted_y_orthog ha hb false _ HX
      exact endo_weighted_zero ha hb true u (endo_weighted_zero ha hb false _
         (endo_cos_modes_unique ha hb _ HY))

#print axioms endo_weight_nonzero
#print axioms endo_weighted_x_orthog
#print axioms endo_weighted_y_orthog
#print axioms endo_all_modes_unique
end EndoConnected
