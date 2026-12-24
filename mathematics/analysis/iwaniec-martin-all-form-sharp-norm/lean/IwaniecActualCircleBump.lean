import IwaniecActualMollifiedC1

/-! A concrete compact smooth Euclidean bump on a fundamental
circle chart, with its actual derivative lifted across the seam.
The support radius is strictly smaller than half a period, so the
constant-zero collars make the seam derivative exact. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ENat
namespace IwaniecMartin
attribute [local instance] Real.fact_zero_lt_one

def actualMollifierBump (x : ℝ) : ℝ := Real.smoothTransition (1-x^2)

def actualScaledBump (t x : ℝ) : ℝ := actualMollifierBump (x/t)

theorem actual_mollifier_bump_properties :
    (∀ x,0≤actualMollifierBump x ∧ actualMollifierBump x≤1) ∧
      (∀ x,1≤|x|→actualMollifierBump x=0) ∧
      (∀ x,|x|<1→0<actualMollifierBump x) ∧
      (∀ x,actualMollifierBump (-x)=actualMollifierBump x) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) actualMollifierBump := by
  refine ⟨fun x=>⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_,?_,?_⟩
  · intro x hx
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (abs_nonneg x)).mpr hx
    rw [sq_abs] at h
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  · intro x hx
    have h := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ)≤1)).mpr hx
    rw [sq_abs] at h
    exact Real.smoothTransition.pos_of_pos (by linarith)
  · intro x
    simp [actualMollifierBump]
  · unfold actualMollifierBump
    exact (Real.smoothTransition.contDiff (n:=(⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_id.pow 2))

theorem actual_scaled_bump_smooth (t : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (actualScaledBump t) :=
  actual_mollifier_bump_properties.2.2.2.2.comp (contDiff_id.div_const t)

theorem actual_scaled_bump_zero (t x : ℝ) (ht : 0<t) (hx : t≤|x|) :
    actualScaledBump t x=0 ∧ deriv (actualScaledBump t) x=0 := by
  have he : actualScaledBump t x=0 := by
    apply actual_mollifier_bump_properties.2.1
    rw [abs_div,abs_of_nonneg ht.le]
    exact (one_le_div ht).mpr hx
  have hm : IsLocalMin (actualScaledBump t) x := by
    apply IsMinOn.isLocalMin (s:=Set.univ) _ (by simp)
    intro y _
    rw [he]
    exact (actual_mollifier_bump_properties.1 _).1
  exact ⟨he,hm.deriv_eq_zero⟩

def actualCircleBump (t : ℝ) (ht : 0<t) (ht2 : t<1/2) : C(UnitAddCircle,ℝ) where
  toFun := AddCircle.liftIco 1 (-1/2) (actualScaledBump t)
  continuous_toFun := by
    apply AddCircle.liftIco_continuous
    · rw [(actual_scaled_bump_zero t _ ht (by rw [abs_of_nonpos (by norm_num : (-1/2:ℝ)≤0)]; linarith)).1,
      (actual_scaled_bump_zero t _ ht (by rw [abs_of_nonneg (by norm_num : (-1/2+1:ℝ)≥0)]; linarith)).1]
    · exact (actual_scaled_bump_smooth t).continuous.continuousOn

def actualCircleBumpJet (t : ℝ) (ht : 0<t) (ht2 : t<1/2) : C(UnitAddCircle,ℝ) where
  toFun := AddCircle.liftIco 1 (-1/2) (deriv (actualScaledBump t))
  continuous_toFun := by
    apply AddCircle.liftIco_continuous
    · rw [(actual_scaled_bump_zero t _ ht (by rw [abs_of_nonpos (by norm_num : (-1/2:ℝ)≤0)]; linarith)).2,
      (actual_scaled_bump_zero t _ ht (by rw [abs_of_nonneg (by norm_num : (-1/2+1:ℝ)≥0)]; linarith)).2]
    · exact (((actual_scaled_bump_smooth t).of_le (by simp : (1:WithTop ℕ∞)≤↑(⊤ : ℕ∞))).continuous_deriv_one).continuousOn

theorem actual_circle_bump_coe (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (x : ℝ) (hx : x∈Ico (-1/2:ℝ) (1/2)) :
    actualCircleBump t ht ht2 (x:UnitAddCircle)=actualScaledBump t x := by
  change AddCircle.liftIco (1:ℝ) (-1/2) (actualScaledBump t) (x:UnitAddCircle)=_
  apply AddCircle.liftIco_coe_apply
  exact ⟨hx.1,by linarith only [hx.2]⟩

theorem actual_circle_bump_jet_coe (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (x : ℝ) (hx : x∈Ico (-1/2:ℝ) (1/2)) :
    actualCircleBumpJet t ht ht2 (x:UnitAddCircle)=deriv (actualScaledBump t) x := by
  change AddCircle.liftIco (1:ℝ) (-1/2) (deriv (actualScaledBump t)) (x:UnitAddCircle)=_
  apply AddCircle.liftIco_coe_apply
  exact ⟨hx.1,by linarith only [hx.2]⟩

theorem actual_circle_representative (q : UnitAddCircle) :
    ∃ x : ℝ,x∈Ico (-1/2:ℝ) (1/2) ∧ (x:UnitAddCircle)=q := by
  let x : Ico (-1/2:ℝ) (-1/2+1) := AddCircle.equivIco 1 (-1/2:ℝ) q
  have hx : x.val∈Ico (-1/2:ℝ) (1/2) := by
    have hh := x.property
    norm_num at hh ⊢
    exact hh
  exact ⟨x.val,hx,(AddCircle.equivIco 1 (-1/2:ℝ)).symm_apply_apply q⟩

theorem actual_circle_bump_nonneg (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (q : UnitAddCircle) : 0≤actualCircleBump t ht ht2 q := by
  obtain ⟨x,hx,rfl⟩ := actual_circle_representative q
  rw [actual_circle_bump_coe _ _ _ _ hx]
  exact (actual_mollifier_bump_properties.1 _).1

theorem actual_circle_bump_even (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (q : UnitAddCircle) : actualCircleBump t ht ht2 (-q)=actualCircleBump t ht ht2 q := by
  obtain ⟨x,hx,rfl⟩ := actual_circle_representative q
  by_cases h : x= -1/2
  · subst x
    have he : (-((-1/2:ℝ):UnitAddCircle))=((-1/2:ℝ):UnitAddCircle) := by
      rw [←AddCircle.coe_neg]
      have h' := AddCircle.coe_add_period (p:=(1:ℝ)) (-1/2:ℝ)
      convert h' using 1 <;> norm_num
    rw [he]
  · have hx' : -x∈Ico (-1/2:ℝ) (1/2) := by
      refine ⟨by linarith only [hx.2],?_⟩
      have hx0 := lt_of_le_of_ne hx.1 (Ne.symm h)
      linarith
    rw [←AddCircle.coe_neg,actual_circle_bump_coe _ _ _ _ hx',actual_circle_bump_coe _ _ _ _ hx]
    unfold actualScaledBump
    rw [neg_div,actual_mollifier_bump_properties.2.2.2.1]

theorem actual_circle_bump_derivative (t : ℝ) (ht : 0<t) (ht2 : t<1/2) (x : ℝ) :
    HasDerivAt (fun s : ℝ=>actualCircleBump t ht ht2 ((x+s:ℝ):UnitAddCircle))
      (actualCircleBumpJet t ht ht2 (x:UnitAddCircle)) 0 := by
  obtain ⟨y,hy,hEq⟩ := actual_circle_representative (x:UnitAddCircle)
  have hFun : (fun s : ℝ=>actualCircleBump t ht ht2 ((x+s:ℝ):UnitAddCircle))=
      (fun s : ℝ=>actualCircleBump t ht ht2 ((y+s:ℝ):UnitAddCircle)) := by
    funext s
    simp only [AddCircle.coe_add]
    rw [hEq]
  rw [hFun,←hEq,actual_circle_bump_jet_coe _ _ _ _ hy]
  by_cases hEnd : y= -1/2
  · subst y
    rw [(actual_scaled_bump_zero t _ ht (by rw [abs_of_nonpos (by norm_num : (-1/2:ℝ)≤0)]; linarith)).2]
    apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).congr_of_eventuallyEq
    have hT : Tendsto (fun s : ℝ=>|s|) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs : Continuous (fun s : ℝ=>|s|)).tendsto (0:ℝ)
    have hNear : ∀ᶠ s : ℝ in 𝓝 0,|s|<1/2-t :=
      hT.eventually (Iio_mem_nhds (show (0:ℝ)<1/2-t by linarith))
    filter_upwards [hNear] with s hs
    have hs' := abs_lt.mp hs
    by_cases hs0 : 0≤s
    · have hrep : -1/2+s∈Ico (-1/2:ℝ) (1/2) := ⟨by linarith,by linarith only [hs'.2,ht]⟩
      rw [actual_circle_bump_coe _ _ _ _ hrep]
      apply (actual_scaled_bump_zero _ _ ht _).1
      rw [abs_of_nonpos (by linarith only [hs'.2,ht] : -1/2+s≤0)]
      linarith only [hs'.2]
    · have hrep : -1/2+s+1∈Ico (-1/2:ℝ) (1/2) := ⟨by linarith only [hs'.1,ht],by linarith⟩
      rw [←AddCircle.coe_add_period (p:=(1:ℝ)) (-1/2+s),actual_circle_bump_coe _ _ _ _ hrep]
      apply (actual_scaled_bump_zero _ _ ht _).1
      rw [abs_of_nonneg (by linarith only [hs'.1,ht] : 0≤ -1/2+s+1)]
      linarith only [hs'.1]
  · have hy0 : y∈Ioo (-1/2:ℝ) (1/2) := ⟨lt_of_le_of_ne hy.1 (Ne.symm hEnd),hy.2⟩
    have hMap : HasDerivAt (fun s : ℝ=>y+s) 1 0 := (hasDerivAt_id (0:ℝ)).const_add y
    have hD := ((actual_scaled_bump_smooth t).differentiable (by norm_num) y).hasDerivAt
    have hD' : HasDerivAt (actualScaledBump t) (deriv (actualScaledBump t) y) (y+0) := by simpa using hD
    have h := hD'.comp 0 hMap
    have hh : HasDerivAt (fun s : ℝ=>actualScaledBump t (y+s)) (deriv (actualScaledBump t) y) 0 := by simpa using h
    apply hh.congr_of_eventuallyEq
    have hN : ∀ᶠ s : ℝ in 𝓝 0,y+s∈Ioo (-1/2:ℝ) (1/2) := by
      exact ((continuous_const.add continuous_id).tendsto (0:ℝ)).eventually (Ioo_mem_nhds (by simpa using hy0.1) (by simpa using hy0.2))
    filter_upwards [hN] with s hs
    exact actual_circle_bump_coe _ _ _ _ ⟨hs.1.le,hs.2⟩

#print axioms IwaniecMartin.actual_mollifier_bump_properties
#print axioms IwaniecMartin.actual_scaled_bump_zero
#print axioms IwaniecMartin.actual_circle_bump_even
#print axioms IwaniecMartin.actual_circle_bump_derivative
end IwaniecMartin
