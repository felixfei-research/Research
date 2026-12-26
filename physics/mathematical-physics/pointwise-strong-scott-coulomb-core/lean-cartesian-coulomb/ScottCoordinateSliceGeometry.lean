import ScottCompactKineticActual
import ScottPhysicalCoordinateIsometry

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
set_option maxHeartbeats 1500000

theorem split_left_apply (e:Fin (d+3)≃Fin d⊕Fin 3)(z:Space (d+3))(i:Fin d):
    ((physicalCoordinateSplit e z).1) i=z (e.symm (.inl i)):=by
  simp [physicalCoordinateSplit,MeasurableEquiv.prodCongr,MeasurableEquiv.sumPiEquivProdPi,
    MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,EuclideanSpace.coe_measurableEquiv,
    EuclideanSpace.coe_measurableEquiv_symm]

theorem split_right_apply (e:Fin (d+3)≃Fin d⊕Fin 3)(z:Space (d+3))(j:Fin 3):
    ((physicalCoordinateSplit e z).2) j=z (e.symm (.inr j)):=by
  simp [physicalCoordinateSplit,MeasurableEquiv.prodCongr,MeasurableEquiv.sumPiEquivProdPi,
    MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,EuclideanSpace.coe_measurableEquiv,
    EuclideanSpace.coe_measurableEquiv_symm]

def sliceEmbed (e:Fin (d+3)≃Fin d⊕Fin 3)(y:Space d)(x:Space 3):Space (d+3):=
  (physicalCoordinateSplit e).symm (y,x)

theorem slice_embed_coord (e:Fin (d+3)≃Fin d⊕Fin 3)(y:Space d)(x:Space 3)(i:Fin (d+3)):
    sliceEmbed e y x i=Sum.elim (fun k=>y k) (fun j=>x j) (e i):=by
  have h:physicalCoordinateSplit e (sliceEmbed e y x)=(y,x):=(physicalCoordinateSplit e).apply_symm_apply _
  rcases hi:e i with k|j
  · have hl:=split_left_apply e (sliceEmbed e y x) k
    rw [h] at hl
    have he:e.symm (.inl k)=i:=by rw [←hi,e.symm_apply_apply]
    rw [he] at hl
    exact hl.symm
  · have hr:=split_right_apply e (sliceEmbed e y x) j
    rw [h] at hr
    have he:e.symm (.inr j)=i:=by rw [←hi,e.symm_apply_apply]
    rw [he] at hr
    exact hr.symm

def tagInjectionLinear (e:Fin (d+3)≃Fin d⊕Fin 3):Space 3→ₗ[ℝ] Space (d+3) where
  toFun x:=WithLp.toLp 2 (fun i=>Sum.elim (fun _=>0) (fun j=>x j) (e i))
  map_add' x y:=by
    ext i
    simp only [PiLp.toLp_apply,PiLp.add_apply]
    cases e i <;> simp
  map_smul' c x:=by
    ext i
    simp only [PiLp.toLp_apply,PiLp.smul_apply]
    cases e i <;> simp

def tagInjection (e:Fin (d+3)≃Fin d⊕Fin 3):Space 3→L[ℝ] Space (d+3):=
  (tagInjectionLinear e).toContinuousLinearMap

theorem tag_injection_coord (e:Fin (d+3)≃Fin d⊕Fin 3)(x:Space 3)(i:Fin (d+3)):
    tagInjection e x i=Sum.elim (fun _=>0) (fun j=>x j) (e i):=rfl

theorem tag_injection_basis (e:Fin (d+3)≃Fin d⊕Fin 3)(j:Fin 3):
    tagInjection e (kineticBasis j)=kineticBasis (e.symm (.inr j)):=by
  ext i
  rw [tag_injection_coord]
  simp only [kineticBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hi:i=e.symm (.inr j) ↔ e i=.inr j:=by
    constructor
    · intro h;rw [h,e.apply_symm_apply]
    · intro h;rw [←h,e.symm_apply_apply]
  simp only [hi]
  cases e i <;> simp

theorem slice_embed_affine (e:Fin (d+3)≃Fin d⊕Fin 3)(y:Space d)(x:Space 3):
    sliceEmbed e y x=tagInjection e x+sliceEmbed e y 0:=by
  ext i
  simp only [slice_embed_coord,PiLp.add_apply,tag_injection_coord]
  cases e i <;> simp

theorem slice_embed_norm (e:Fin (d+3)≃Fin d⊕Fin 3)(y:Space d)(x:Space 3):‖x‖≤‖sliceEmbed e y x‖:=by
  have h:=physical_coordinate_split_norm_sq e (sliceEmbed e y x)
  rw [show physicalCoordinateSplit e (sliceEmbed e y x)=(y,x) from (physicalCoordinateSplit e).apply_symm_apply _] at h
  exact le_of_not_gt (fun hlt=>by nlinarith [norm_nonneg (sliceEmbed e y x),sq_nonneg ‖y‖])

def coordinateSlice (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(y:Space d)(x:Space 3):H:=
  G (sliceEmbed e y x)

theorem coordinate_slice_smooth (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)
    (hG:ContDiff ℝ 2 G)(y:Space d):ContDiff ℝ 2 (coordinateSlice e G y):=by
  have he:sliceEmbed e y=fun x=>tagInjection e x+sliceEmbed e y 0:=funext (slice_embed_affine e y)
  show ContDiff ℝ 2 (G ∘ sliceEmbed e y)
  rw [he]
  exact hG.comp ((tagInjection e).contDiff.add contDiff_const)

theorem coordinate_slice_support (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)
    (hG:HasCompactSupport G)(y:Space d):HasCompactSupport (coordinateSlice e G y):=by
  obtain ⟨R,hR⟩:∃ R,tsupport G⊆closedBall 0 R:=
    (show IsCompact (tsupport G) from hG).isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space 3) R)
  intro x hx
  have hz:sliceEmbed e y x∈tsupport G:=subset_tsupport _ hx
  have hnorm:‖sliceEmbed e y x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hR hz
  simpa [mem_closedBall,dist_zero_right] using (slice_embed_norm e y x).trans hnorm

/-- Each selected physical Cartesian derivative commutes with the actual
 affine spectator slice, without an abstract coordinate assumption. -/
theorem coordinate_slice_first (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(hG:ContDiff ℝ 1 G)
    (y:Space d)(x:Space 3)(j:Fin 3):
    dirDeriv (coordinateSlice e G y) (kineticBasis j) x=
      dirDeriv G (kineticBasis (e.symm (.inr j))) (sliceEmbed e y x):=by
  let A:=tagInjection e
  let c:=sliceEmbed e y 0
  have he:sliceEmbed e y=fun x=>A x+c:=funext (slice_embed_affine e y)
  have hd:=((hG.differentiable (by norm_num)) (A x+c)).hasFDerivAt.comp x (A.hasFDerivAt.add_const c)
  unfold dirDeriv coordinateSlice
  rw [he]
  change fderiv ℝ (G ∘ (fun x=>A x+c)) x _ = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,tag_injection_basis]

theorem coordinate_slice_second (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(hG:ContDiff ℝ 2 G)
    (y:Space d)(x:Space 3)(i j:Fin 3):
    dirDeriv (dirDeriv (coordinateSlice e G y) (kineticBasis j)) (kineticBasis i) x=
      dirDeriv (dirDeriv G (kineticBasis (e.symm (.inr j)))) (kineticBasis (e.symm (.inr i))) (sliceEmbed e y x):=by
  have h1:dirDeriv (coordinateSlice e G y) (kineticBasis j)=
      coordinateSlice e (dirDeriv G (kineticBasis (e.symm (.inr j)))) y:=
    funext (fun x=>coordinate_slice_first e G (hG.of_le (by norm_num)) y x j)
  rw [h1,coordinate_slice_first _ _ (smooth_dirDeriv_contDiff G hG _) y x i]

def selectedTagIndices (e:Fin (d+3)≃Fin d⊕Fin 3):Finset (Fin (d+3)):=
  Finset.univ.image (fun j:Fin 3=>e.symm (.inr j))

theorem coordinate_slice_laplacian (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(hG:ContDiff ℝ 2 G)
    (y:Space d)(x:Space 3):
    ScottFourier.realNegLap (coordinateSlice e G y) x=componentNegLap (selectedTagIndices e) G (sliceEmbed e y x):=by
  unfold ScottFourier.realNegLap componentNegLap selectedTagIndices
  change -(∑ j:Fin 3,dirDeriv (dirDeriv (coordinateSlice e G y) (kineticBasis j)) (kineticBasis j) x)=_
  rw [Finset.sum_image]
  · simp_rw [coordinate_slice_second e G hG]
  · intro a _ b _ h
    exact Sum.inr.inj (e.symm.injective h)

end
end ScottKinetic
#print axioms ScottKinetic.coordinate_slice_smooth
#print axioms ScottKinetic.coordinate_slice_support
#print axioms ScottKinetic.coordinate_slice_first
#print axioms ScottKinetic.coordinate_slice_laplacian
