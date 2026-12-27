import ChasmanActualRadialExclusion

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

abbrev PlateOG (d:ℕ):=↥(Matrix.orthogonalGroup (Fin d) ℝ)

lemma plate_ortho_transpose_mul {d:ℕ}(R:PlateOG d):
    (R:Matrix (Fin d) (Fin d) ℝ)ᵀ*(R:Matrix (Fin d) (Fin d) ℝ)=1:=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp R.property

lemma plate_ortho_mul_transpose {d:ℕ}(R:PlateOG d):
    (R:Matrix (Fin d) (Fin d) ℝ)*(R:Matrix (Fin d) (Fin d) ℝ)ᵀ=1:=
  (Matrix.mem_orthogonalGroup_iff _ _).mp R.property

lemma plate_ortho_inv_matrix {d:ℕ}(R:PlateOG d):
    ((R⁻¹:PlateOG d):Matrix (Fin d) (Fin d) ℝ)=(R:Matrix (Fin d) (Fin d) ℝ)ᵀ:=by
  change star (R:Matrix (Fin d) (Fin d) ℝ)=_
  ext i j
  simp [Matrix.star_eq_conjTranspose]

lemma plate_ortho_transpose_continuous {d:ℕ}:
    Continuous (fun R:Matrix (Fin d) (Fin d) ℝ=>Rᵀ):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply i).comp (continuous_apply j)

instance plateOGContinuousInv (d:ℕ):ContinuousInv (PlateOG d):=by
  refine ⟨?_⟩
  have H:Continuous (fun R:PlateOG d=>((R:Matrix (Fin d) (Fin d) ℝ)ᵀ)):=
    plate_ortho_transpose_continuous.comp continuous_subtype_val
  have hE:(fun R:PlateOG d=>R⁻¹)=(fun R=>⟨(R:Matrix (Fin d) (Fin d) ℝ)ᵀ,by
      rw [←plate_ortho_inv_matrix];exact (R⁻¹).property⟩):=by
    funext R;apply Subtype.ext;exact plate_ortho_inv_matrix R
  rw [hE]
  exact H.subtype_mk _

instance plateOGTopologicalGroup (d:ℕ):IsTopologicalGroup (PlateOG d):=⟨⟩
instance plateOGMeasurableSpace (d:ℕ):MeasurableSpace (PlateOG d):=borel _
instance plateOGBorelSpace (d:ℕ):BorelSpace (PlateOG d):=⟨rfl⟩

lemma plate_ortho_entry_abs_le {d:ℕ}(R:PlateOG d)(i j:Fin d):
    |(R:Matrix (Fin d) (Fin d) ℝ) i j|≤1:=by
  have H:=congrFun (congrFun (plate_ortho_mul_transpose R) i) i
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at H
  simp only [Matrix.transpose_apply,←pow_two] at H
  have HH:(R:Matrix (Fin d) (Fin d) ℝ) i j^2≤∑k,(R:Matrix (Fin d) (Fin d) ℝ) i k^2:=
    Finset.single_le_sum (f:=fun k:Fin d=>(R:Matrix (Fin d) (Fin d) ℝ) i k^2)
      (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
  rw [H] at HH
  apply le_of_sq_le_sq _ zero_le_one
  simpa only [sq_abs,one_pow] using HH

instance plateOGCompact (d:ℕ):CompactSpace (PlateOG d):=by
  apply isCompact_iff_compactSpace.mp
  let S:Set (Matrix (Fin d) (Fin d) ℝ):=↑(Matrix.orthogonalGroup (Fin d) ℝ)
  change IsCompact S
  have hS:IsClosed S:=by
    have E:S={R:Matrix (Fin d) (Fin d) ℝ|R*Rᵀ=1}:=by
      ext R;exact Matrix.mem_orthogonalGroup_iff _ _
    rw [E]
    exact isClosed_eq (continuous_id.mul plate_ortho_transpose_continuous) continuous_const
  let a:Fin d→Fin d→ℝ:=fun _ _=> -1
  let b:Fin d→Fin d→ℝ:=fun _ _=>1
  have hK:IsCompact (Icc a b):=isCompact_Icc
  apply hK.of_isClosed_subset hS
  intro R hR
  change a≤R∧R≤b
  constructor
  · intro i j
    exact (abs_le.mp (plate_ortho_entry_abs_le ⟨R,hR⟩ i j)).1
  · intro i j
    exact (abs_le.mp (plate_ortho_entry_abs_le ⟨R,hR⟩ i j)).2

/-- Actual compact real orthogonal group with normalized Haar
probability, using the entire group as the positive compact. -/
def plateOGWhole (d:ℕ):TopologicalSpace.PositiveCompacts (PlateOG d):=
  ⟨⟨univ,isCompact_univ⟩,by rw [interior_univ];exact ⟨1,mem_univ _⟩⟩

def plateOGHaar (d:ℕ):Measure (PlateOG d):=Measure.haarMeasure (plateOGWhole d)

instance plateOGHaarProbability (d:ℕ):IsProbabilityMeasure (plateOGHaar d):=by
  constructor
  exact Measure.haarMeasure_self (K₀:=plateOGWhole d)

instance plateOGHaarIsHaar (d:ℕ):(plateOGHaar d).IsHaarMeasure:=by
  unfold plateOGHaar;infer_instance

#print axioms plate_ortho_entry_abs_le
#print axioms plateOGHaarProbability
end
end ChasmanFreePlate
