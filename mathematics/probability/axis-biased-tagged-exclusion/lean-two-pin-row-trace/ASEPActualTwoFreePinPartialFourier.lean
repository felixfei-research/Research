import ASEPActualTwoFreePinCoordinates
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

abbrev TwoPinTorus:=UnitTorus2×UnitTorus2
def twoPinHaar:Measure TwoPinTorus:=(volume:Measure UnitTorus2).prod volume
local instance : IsProbabilityMeasure twoPinHaar:=by unfold twoPinHaar;infer_instance

def freeTwoPinMode {m:ℕ} (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2)) (w:FreeTupleTorus m×TwoPinTorus):ℂ:=
  mFourier (-k) w.2.1*mFourier (-l) w.2.2*twoPinProductSpectrum v w

theorem freeTwoPinMode_memLp {m:ℕ} (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2)):
    MemLp (freeTwoPinMode k l v) 2 ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar):=by
  apply (twoPinProductSpectrum_memLp v).mono
  · exact (((mFourier (-k)).continuous.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable.mul
      (((mFourier (-l)).continuous.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable)).mul (twoPinProductSpectrum_memLp v).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro w
    rw [freeTwoPinMode,norm_mul,norm_mul,mFourier_point_norm,mFourier_point_norm,one_mul,one_mul]

def freeTwoPinPartialSpectrum {m:ℕ} (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2)) (z:FreeTupleTorus m):ℂ:=
  ∫ q:TwoPinTorus,freeTwoPinMode k l v (z,q) ∂twoPinHaar

theorem freeTwoPinPartial_memLp {m:ℕ} (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2)):
    MemLp (freeTwoPinPartialSpectrum k l v) 2 volume:=by
  let H:=freeTwoPinMode k l v
  have hH:=freeTwoPinMode_memLp k l v
  have hH1:=hH.integrable (by norm_num)
  have hH2:Integrable (fun q=>‖H q‖^2) ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar):=by
    have h:=hH.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using h
  have hai:Integrable (freeTwoPinPartialSpectrum k l v) volume:=hH1.integral_prod_left
  apply (memLp_two_iff_integrable_sq_norm hai.aestronglyMeasurable).mpr
  apply Integrable.mono' hH2.integral_prod_left
  · exact hai.aestronglyMeasurable.norm.pow _
  · have hA:=hH1.prod_right_ae
    have hB:=hH2.prod_right_ae
    filter_upwards [hA,hB] with y hy1 hy2
    have hν:MeasureTheory.MemLp (fun x:TwoPinTorus=>H (y,x)) 2 twoPinHaar:=
      (memLp_two_iff_integrable_sq_norm hy1.aestronglyMeasurable).mpr hy2
    have h:=norm_integral_le_integral_norm (μ:=twoPinHaar) (fun x:TwoPinTorus=>H (y,x))
    have h2:Real.HolderConjugate (2:ℝ) 2:=by norm_num [Real.holderConjugate_iff]
    have hha:MemLp (fun x:TwoPinTorus=>‖H (y,x)‖) (ENNReal.ofReal 2) twoPinHaar:=by simpa using hν.norm
    have hb:MemLp (fun _:TwoPinTorus=>(1:ℝ)) (ENNReal.ofReal 2) twoPinHaar:=memLp_const 1
    have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=twoPinHaar) h2
      (Filter.Eventually.of_forall fun x=>norm_nonneg (H (y,x))) (Filter.Eventually.of_forall fun _=>zero_le_one) hha hb
    simp only [mul_one,integral_const,smul_eq_mul] at hh
    norm_num [Measure.real_def,MeasureTheory.measure_univ] at hh
    rw [←Real.sqrt_eq_rpow] at hh
    have hs:=h.trans hh
    have hq:0≤∫ x:TwoPinTorus,‖H (y,x)‖^2 ∂twoPinHaar:=integral_nonneg fun _=>sq_nonneg _
    have hsq:‖∫ x:TwoPinTorus,H (y,x) ∂twoPinHaar‖^2≤∫ x:TwoPinTorus,‖H (y,x)‖^2 ∂twoPinHaar:=by
      have he:‖∫ x:TwoPinTorus,H (y,x) ∂twoPinHaar‖^2≤(√(∫ x:TwoPinTorus,‖H (y,x)‖^2 ∂twoPinHaar))^2:=
         (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hs
      rwa [Real.sq_sqrt hq] at he
    change ‖‖freeTwoPinPartialSpectrum k l v y‖^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hsq

def freeTwoPinPartialLp {m:ℕ} (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2)):FreeTupleL2 m:=
  (freeTwoPinPartial_memLp k l v).toLp _

def freeTwoPinModeFull {m:ℕ} (p:FreeTupleIndex m→ℤ) (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2))
    (w:FreeTupleTorus m×TwoPinTorus):ℂ:=mFourier (-p) w.1*freeTwoPinMode k l v w

theorem freeTwoPinModeFull_integrable {m:ℕ} (p:FreeTupleIndex m→ℤ) (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2)):
    Integrable (freeTwoPinModeFull p k l v) ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar):=by
  have hm:MemLp (freeTwoPinModeFull p k l v) 2 ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar):=by
    apply (freeTwoPinMode_memLp k l v).mono
    · exact ((mFourier (-p)).continuous.comp continuous_fst).aestronglyMeasurable.mul (freeTwoPinMode_memLp k l v).aestronglyMeasurable
    · apply Filter.Eventually.of_forall;intro q
      rw [freeTwoPinModeFull,norm_mul,freeMonomial_norm,one_mul]
  exact hm.integrable (by norm_num)

theorem freeTwoPinPartialCoeff {m:ℕ} (p:FreeTupleIndex m→ℤ) (k l:Fin 2→ℤ) (v:FreeTupleL2 (m+2)):
    mFourierCoeff v (freeTwoPinJoin p k l)=mFourierCoeff (freeTwoPinPartialLp k l v) p:=by
  unfold mFourierCoeff
  have hp:= (MeasurePreserving.symm (freeTwoPinTorusSplit m) (freeTwoPinTorusSplit_MP m)).integral_comp
    (freeTwoPinTorusSplit m).symm.measurableEmbedding
    (fun z:FreeTupleTorus (m+2)=> mFourier (-freeTwoPinJoin p k l) z • v z)
  change (∫ z:FreeTupleTorus (m+2),mFourier (-freeTwoPinJoin p k l) z • v z ∂(volume:Measure (FreeTupleTorus (m+2))))=_
  rw [←hp]
  have he:(fun q:FreeTupleTorus m×TwoPinTorus=>mFourier (-freeTwoPinJoin p k l) ((freeTwoPinTorusSplit m).symm q) • v ((freeTwoPinTorusSplit m).symm q))=freeTwoPinModeFull p k l v:=by
    funext q
    obtain ⟨z,q,r⟩:=q
    rw [freeTwoPinJoin_neg,freeTwoPinJoin_character]
    unfold freeTwoPinModeFull freeTwoPinMode twoPinProductSpectrum
    simp only [smul_eq_mul];ring
  rw [he]
  change (∫ z:FreeTupleTorus m×TwoPinTorus,freeTwoPinModeFull p k l v z ∂((volume:Measure (FreeTupleTorus m)).prod twoPinHaar))=_
  rw [integral_prod _ (freeTwoPinModeFull_integrable p k l v)]
  apply integral_congr_ae
  filter_upwards [(freeTwoPinPartial_memLp k l v).coeFn_toLp] with z hz
  change freeTwoPinPartialLp k l v z=freeTwoPinPartialSpectrum k l v z at hz
  rw [hz,smul_eq_mul]
  unfold freeTwoPinModeFull freeTwoPinPartialSpectrum
  exact integral_const_mul (mFourier (-p) z) (fun q:TwoPinTorus=>freeTwoPinMode k l v (z,q))

theorem freeTwoPinPartialPhysicalCoeff {m:ℕ} (u:FreeTupleSequence (m+2)) (k l:Fin 2→ℤ) (p:FreeTupleIndex m→ℤ):
    mFourierBasis.repr (freeTwoPinPartialLp k l (freeTupleSpectrum u)) p=u (freeTwoPinJoin p k l):=by
  rw [mFourierBasis_repr,←freeTwoPinPartialCoeff p k l]
  have h:mFourierBasis.repr (freeTupleSpectrum u)=u:=by unfold freeTupleSpectrum;exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [←mFourierBasis_repr,h]

#print axioms freeTwoPinPartial_memLp
#print axioms freeTwoPinPartialPhysicalCoeff
end
end ASEPTwoPin
