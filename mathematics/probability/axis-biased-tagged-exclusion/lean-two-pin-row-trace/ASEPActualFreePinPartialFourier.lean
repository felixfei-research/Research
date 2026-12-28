import ASEPActualFreePinCoordinates
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def pinProductSpectrum {m:ℕ} (v:FreeTupleL2 (m+1)) (w:FreeTupleTorus m×UnitTorus2):ℂ:=
  v ((freePinTorusSplit m).symm w)
theorem pinProductSpectrum_memLp {m:ℕ} (v:FreeTupleL2 (m+1)):
    MemLp (pinProductSpectrum v) 2 ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=
  (Lp.memLp v).comp_measurePreserving (MeasurePreserving.symm (freePinTorusSplit m) (freePinTorusSplit_MP m))

def freePinMode {m:ℕ} (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1)) (w:FreeTupleTorus m×UnitTorus2):ℂ:=
  mFourier (-k) w.2*pinProductSpectrum v w

theorem freePinMode_memLp {m:ℕ} (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1)):
    MemLp (freePinMode k v) 2 ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=by
  apply (pinProductSpectrum_memLp v).mono
  · exact ((mFourier (-k)).continuous.comp continuous_snd).aestronglyMeasurable.mul (pinProductSpectrum_memLp v).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro w
    rw [freePinMode,norm_mul,mFourier_point_norm,one_mul]

def freePinPartialSpectrum {m:ℕ} (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1)) (z:FreeTupleTorus m):ℂ:=
  ∫ q:UnitTorus2,freePinMode k v (z,q)

theorem freePinPartial_memLp {m:ℕ} (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1)):
    MemLp (freePinPartialSpectrum k v) 2 volume:=by
  let H:=freePinMode k v
  have hH:=freePinMode_memLp k v
  have hH1:=hH.integrable (by norm_num)
  have hH2:Integrable (fun q=>‖H q‖^2) ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=by
    have h:=hH.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using h
  have hai:Integrable (freePinPartialSpectrum k v) volume:=hH1.integral_prod_left
  apply (memLp_two_iff_integrable_sq_norm hai.aestronglyMeasurable).mpr
  apply Integrable.mono' hH2.integral_prod_left
  · exact hai.aestronglyMeasurable.norm.pow _
  · have hA:=hH1.prod_right_ae
    have hB:=hH2.prod_right_ae
    filter_upwards [hA,hB] with y hy1 hy2
    have hν:MeasureTheory.MemLp (fun x:UnitTorus2=>H (y,x)) 2 volume:=
      (memLp_two_iff_integrable_sq_norm hy1.aestronglyMeasurable).mpr hy2
    have h:=norm_integral_le_integral_norm (μ:=volume) (fun x:UnitTorus2=>H (y,x))
    have h2:Real.HolderConjugate (2:ℝ) 2:=by norm_num [Real.holderConjugate_iff]
    have hha:MemLp (fun x:UnitTorus2=>‖H (y,x)‖) (ENNReal.ofReal 2) volume:=by simpa using hν.norm
    have hb:MemLp (fun _:UnitTorus2=>(1:ℝ)) (ENNReal.ofReal 2) volume:=memLp_const 1
    have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) h2
      (Filter.Eventually.of_forall fun x=>norm_nonneg (H (y,x))) (Filter.Eventually.of_forall fun _=>zero_le_one) hha hb
    simp only [mul_one,integral_const,smul_eq_mul] at hh
    norm_num [Measure.real_def,MeasureTheory.measure_univ] at hh
    rw [←Real.sqrt_eq_rpow] at hh
    have hs:=h.trans hh
    have hq:0≤∫ x:UnitTorus2,‖H (y,x)‖^2:=integral_nonneg fun _=>sq_nonneg _
    have hsq:‖∫ x:UnitTorus2,H (y,x)‖^2≤∫ x:UnitTorus2,‖H (y,x)‖^2:=by
      have he:‖∫ x:UnitTorus2,H (y,x)‖^2≤(√(∫ x:UnitTorus2,‖H (y,x)‖^2))^2:=
         (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hs
      rwa [Real.sq_sqrt hq] at he
    change ‖‖freePinPartialSpectrum k v y‖^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hsq

def freePinPartialLp {m:ℕ} (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1)):FreeTupleL2 m:=
  (freePinPartial_memLp k v).toLp _

theorem freePinJoin_neg {m:ℕ} (p:FreeTupleIndex m→ℤ) (k:Fin 2→ℤ):
    -(freePinJoin p k)=freePinJoin (-p) (-k):=by
  funext i;unfold freePinJoin;simp only [Pi.neg_apply]
  cases (freePinIndexSplit m i) <;> rfl

def freePinModeFull {m:ℕ} (p:FreeTupleIndex m→ℤ) (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1))
    (w:FreeTupleTorus m×UnitTorus2):ℂ:=mFourier (-p) w.1*freePinMode k v w

theorem freePinModeFull_integrable {m:ℕ} (p:FreeTupleIndex m→ℤ) (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1)):
    Integrable (freePinModeFull p k v) ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=by
  have hm:MemLp (freePinModeFull p k v) 2 ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=by
    apply (freePinMode_memLp k v).mono
    · exact ((mFourier (-p)).continuous.comp continuous_fst).aestronglyMeasurable.mul (freePinMode_memLp k v).aestronglyMeasurable
    · apply Filter.Eventually.of_forall;intro q
      rw [freePinModeFull,norm_mul,freeMonomial_norm,one_mul]
  exact hm.integrable (by norm_num)

theorem freePinPartialCoeff {m:ℕ} (p:FreeTupleIndex m→ℤ) (k:Fin 2→ℤ) (v:FreeTupleL2 (m+1)):
    mFourierCoeff v (freePinJoin p k)=mFourierCoeff (freePinPartialLp k v) p:=by
  unfold mFourierCoeff
  have hp:= (MeasurePreserving.symm (freePinTorusSplit m) (freePinTorusSplit_MP m)).integral_comp
    (freePinTorusSplit m).symm.measurableEmbedding
    (fun z:FreeTupleTorus (m+1)=> mFourier (-freePinJoin p k) z • v z)
  change (∫ z:FreeTupleTorus (m+1),mFourier (-freePinJoin p k) z • v z ∂(volume:Measure (FreeTupleTorus (m+1))))=_
  rw [←hp]
  have he:(fun q:FreeTupleTorus m×UnitTorus2=>mFourier (-freePinJoin p k) ((freePinTorusSplit m).symm q) • v ((freePinTorusSplit m).symm q))=freePinModeFull p k v:=by
    funext q
    rw [freePinTorusSplit_symm,freePinJoin_neg,freePinJoin_character]
    unfold freePinModeFull freePinMode pinProductSpectrum
    rw [freePinTorusSplit_symm]
    simp only [smul_eq_mul];ring
  rw [he,integral_prod _ (freePinModeFull_integrable p k v)]
  apply integral_congr_ae
  filter_upwards [(freePinPartial_memLp k v).coeFn_toLp] with z hz
  change freePinPartialLp k v z=freePinPartialSpectrum k v z at hz
  rw [hz,smul_eq_mul]
  unfold freePinModeFull freePinPartialSpectrum
  exact integral_const_mul (mFourier (-p) z) (fun q:UnitTorus2=>freePinMode k v (z,q))

theorem freePinPartialPhysicalCoeff {m:ℕ} (u:FreeTupleSequence (m+1)) (k:Fin 2→ℤ) (p:FreeTupleIndex m→ℤ):
    mFourierBasis.repr (freePinPartialLp k (freeTupleSpectrum u)) p=u (freePinJoin p k):=by
  rw [mFourierBasis_repr,←freePinPartialCoeff p k]
  have h:mFourierBasis.repr (freeTupleSpectrum u)=u:=by unfold freeTupleSpectrum;exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [←mFourierBasis_repr,h]

#print axioms freePinPartial_memLp
#print axioms freePinPartialPhysicalCoeff
end
end ASEPTwoPin
