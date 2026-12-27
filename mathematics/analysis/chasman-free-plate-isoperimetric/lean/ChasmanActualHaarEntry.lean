import ChasmanActualHaarRadial

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

def plateEntryWeight {d:ℕ}(j k:Fin d)(R:PlateOG d):ℝ:=(R:Matrix (Fin d) (Fin d) ℝ) j k

lemma plate_entry_meas {d:ℕ}(j k:Fin d):Measurable (plateEntryWeight j k):=by
  have h0:Continuous (fun R:PlateOG d=>(R:Matrix (Fin d) (Fin d) ℝ)):=continuous_subtype_val
  have h1:Continuous (fun R:PlateOG d=>(R:Matrix (Fin d) (Fin d) ℝ) j):=(continuous_apply j).comp h0
  exact ((continuous_apply k).comp h1).measurable

def plateSphereF {d:ℕ}(F:(Fin d→ℝ)→ℝ)(x:Fin d→ℝ)(R:PlateOG d):ℝ:=
  F (plateOrthoEquiv R⁻¹ x)

def plateEntryAvg {d:ℕ}(F:(Fin d→ℝ)→ℝ)(k:Fin d)(x:Fin d→ℝ):Fin d→ℝ:=
  fun j=>plateHaarAvgF (plateEntryWeight j k) F x

lemma plate_sphere_slice_transport {d:ℕ}(S:PlateOG d)(F:(Fin d→ℝ)→ℝ)(R:PlateOG d)(x:Fin d→ℝ):
    plateSphereF F (plateOrthoEquiv S x) (S*R)=plateSphereF F x R:=by
  unfold plateSphereF
  rw [_root_.mul_inv_rev,plate_ortho_apply_mul R⁻¹ S⁻¹,←plate_ortho_apply_mul S⁻¹ S,inv_mul_cancel]
  have hI:plateOrthoEquiv (1:PlateOG d) x=x:=by change (1:Matrix (Fin d) (Fin d) ℝ)*ᵥx=x;exact Matrix.one_mulVec _
  rw [hI]

lemma plate_sphere_slice_integrable {d:ℕ}(S:PlateOG d)(F:(Fin d→ℝ)→ℝ)(x:Fin d→ℝ)
    (hI:Integrable (plateSphereF F x) (plateOGHaar d)):
    Integrable (plateSphereF F (plateOrthoEquiv S x)) (plateOGHaar d):=by
  have hC:Integrable ((plateSphereF F (plateOrthoEquiv S x)) ∘ fun R=>S*R) (plateOGHaar d):=by
    convert hI using 1
    funext R;exact plate_sphere_slice_transport S F R x
  exact ((measurePreserving_mul_left (plateOGHaar d) S).integrable_comp_emb
    (MeasurableEquiv.mulLeft S).measurableEmbedding).mp hC

lemma plate_entry_slice_integrable {d:ℕ}(F:(Fin d→ℝ)→ℝ)(x:Fin d→ℝ)
    (hI:Integrable (plateSphereF F x) (plateOGHaar d))(j k:Fin d):
    Integrable (fun R=>plateEntryWeight j k R*plateSphereF F x R) (plateOGHaar d):=by
  apply hI.norm.mono' ((plate_entry_meas j k).aestronglyMeasurable.mul hI.aestronglyMeasurable)
  exact Eventually.of_forall (fun R=>by
    change ‖plateEntryWeight j k R*plateSphereF F x R‖≤‖plateSphereF F x R‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    simpa [plateEntryWeight] using mul_le_mul_of_nonneg_right (plate_ortho_entry_abs_le R j k) (abs_nonneg (plateSphereF F x R)))

lemma plate_haar_entry_integral {d:ℕ}(F:(Fin d→ℝ)→ℝ)(k j:Fin d)(x:Fin d→ℝ):
    plateEntryAvg F k x j=∫R,plateEntryWeight j k R*plateSphereF F x R ∂(plateOGHaar d):=rfl

/-- The actual matrix-entry moments are vector-equivariant. In
particular each column is fixed by all orthogonal maps that fix x. -/
theorem plate_haar_entry_equivariant {d:ℕ}(F:(Fin d→ℝ)→ℝ)(k:Fin d)
    (S:PlateOG d)(x:Fin d→ℝ)(hI:Integrable (plateSphereF F x) (plateOGHaar d)):
    plateEntryAvg F k (plateOrthoEquiv S x)=plateOrthoEquiv S (plateEntryAvg F k x):=by
  let ν:=plateOGHaar d
  ext j
  rw [plate_haar_entry_integral]
  have HM: (∫R,plateEntryWeight j k (S*R)*plateSphereF F (plateOrthoEquiv S x) (S*R) ∂ν)=
    ∫R,plateEntryWeight j k R*plateSphereF F (plateOrthoEquiv S x) R ∂ν:=
    (measurePreserving_mul_left ν S).integral_comp (MeasurableEquiv.mulLeft S).measurableEmbedding
      (fun R=>plateEntryWeight j k R*plateSphereF F (plateOrthoEquiv S x) R)
  rw [←HM]
  simp_rw [plate_sphere_slice_transport S F]
  have EQ(R:PlateOG d):plateEntryWeight j k (S*R)*plateSphereF F x R=
    ∑i,plateEntryWeight j i S*(plateEntryWeight i k R*plateSphereF F x R):=by
    change ((S:Matrix (Fin d) (Fin d) ℝ)*(R:Matrix (Fin d) (Fin d) ℝ)) j k*_=_
    rw [Matrix.mul_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _=>by unfold plateEntryWeight;ring)
  simp_rw [EQ]
  rw [integral_finset_sum _ (fun i _=>(plate_entry_slice_integrable F x hI i k).const_mul _)]
  simp only [integral_const_mul]
  change _=∑i,plateEntryWeight j i S*plateEntryAvg F k x i
  simp_rw [plate_haar_entry_integral]

lemma plate_haar_trace_entry_sum {d:ℕ}(F:(Fin d→ℝ)→ℝ)(x:Fin d→ℝ)
    (hI:Integrable (plateSphereF F x) (plateOGHaar d)):
    plateHaarAvgF (plateTraceWeight d) F x=(d:ℝ)*(∑j,plateEntryAvg F j x j):=by
  unfold plateHaarAvgF plateProbabilityAverage plateHaarRotF plateTraceWeight plateRotFun
  change (∫R,(d:ℝ)*(∑j,plateEntryWeight j j R)*plateSphereF F x R ∂(plateOGHaar d))=_
  simp_rw [mul_assoc,Finset.sum_mul,integral_const_mul]
  rw [integral_finset_sum _ (fun j _=>plate_entry_slice_integrable F x hI j j)]
  simp_rw [plate_haar_entry_integral]

#print axioms plate_sphere_slice_integrable
#print axioms plate_haar_entry_equivariant
#print axioms plate_haar_trace_entry_sum
end
end ChasmanFreePlate
