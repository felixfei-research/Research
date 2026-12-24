import IwaniecActualTransverseNormalized

/-! Exact product Lebesgue integration and transverse dilation
for the actual normalized lower-witness fields. -/
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualMixedFinEquiv (m : ℕ) : (Fin (2+m)→ℝ) ≃ᵐ (Fin 2→ℝ)×(Fin m→ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2⊕Fin m=>ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2⊕Fin m=>ℝ))

theorem actual_mixed_fin_equiv_formula (m : ℕ) (x : Fin (2+m)→ℝ) :
    actualMixedFinEquiv m x=(actualMixedHead m x,actualMixedTransverse m x) := by
  simp [actualMixedFinEquiv,MeasurableEquiv.piCongrLeft,MeasurableEquiv.sumPiEquivProdPi,Equiv.piCongrLeft_apply,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,actualMixedHead,actualMixedTransverse]
  exact ⟨rfl,rfl⟩

theorem actual_mixed_fin_integral (m : ℕ) (f : (Fin 2→ℝ)×(Fin m→ℝ)→ℝ) :
    (∫ x : Fin (2+m)→ℝ,f (actualMixedHead m x,actualMixedTransverse m x))=
      ∫ z : (Fin 2→ℝ)×(Fin m→ℝ),f z := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin 2⊕Fin m=>(volume:Measure ℝ)) finSumFinEquiv.symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2⊕Fin m=>(volume:Measure ℝ))
  have h : MeasurePreserving (actualMixedFinEquiv m) volume volume := h2.comp h1
  simp_rw [←actual_mixed_fin_equiv_formula]
  exact h.integral_comp (actualMixedFinEquiv m).measurableEmbedding f

theorem actual_fixed_product_transverse_dilation (m : ℕ) (L : ℝ) (hL : 0<L)
    (f : (Fin 2→ℝ)×(Fin m→ℝ)→ℝ) (hf : Continuous f)
    (hz : ∀ z,z∉actualMixedFixedK m→f z=0) :
    (∫ z : (Fin 2→ℝ)×(Fin m→ℝ),f (z.1,L⁻¹ • z.2))=L^m*(∫ z,f z) := by
  have hI : Integrable f := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (actual_mixed_fixed_compact m) hz)
  let K' : Set ((Fin 2→ℝ)×(Fin m→ℝ)) := Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 (2*L)
  have hK' : IsCompact K' := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hI' : Integrable (fun z : (Fin 2→ℝ)×(Fin m→ℝ)=>f (z.1,L⁻¹ • z.2)) := by
    apply (hf.comp (continuous_fst.prodMk (continuous_const.smul continuous_snd))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hK'
    intro z hz'
    apply hz
    intro h
    apply hz'
    have h' : ‖z.1‖≤2 ∧ ‖L⁻¹ • z.2‖≤2 := by
      simpa [actualMixedFixedK,Metric.mem_closedBall,dist_zero_right] using h
    have h2 := h'.2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hL.le)] at h2
    have h2' : ‖z.2‖≤2*L := by
      rw [←div_eq_inv_mul] at h2
      exact (div_le_iff₀ hL).mp h2
    simpa [K',Metric.mem_closedBall,dist_zero_right] using And.intro h'.1 h2'
  change (∫ z, f (z.1,L⁻¹ • z.2) ∂(volume:Measure (Fin 2→ℝ)).prod volume)=
    L^m*(∫ z,f z ∂(volume:Measure (Fin 2→ℝ)).prod volume)
  rw [integral_prod _ hI',integral_prod _ hI]
  have hScale (x : Fin 2→ℝ) : (∫ y : Fin m→ℝ,f (x,L⁻¹ • y))=
      L^m*(∫ y : Fin m→ℝ,f (x,y)) := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fun y : Fin m→ℝ=>f (x,y))
      L⁻¹ (hR:=inv_nonneg.mpr hL.le)
    simpa [Module.finrank_pi,Fintype.card_fin,inv_pow,smul_eq_mul] using h
  simp_rw [hScale]
  exact integral_const_mul _ _

def actualTransverseCutoffMass (m : ℕ) (p : ℝ) : ℝ :=
  ∫ y : Fin m→ℝ,((actualEuclideanCutoff 1 (by norm_num)).value y)^p

theorem actual_transverse_cutoff_mass_pos (m : ℕ) (p : ℝ) (hp : 0<p) :
    0<actualTransverseCutoffMass m p := by
  let f (y : Fin m→ℝ) := ((actualEuclideanCutoff 1 (by norm_num)).value y)^p
  have hC : Continuous f := (actualEuclideanCutoff (d:=Fin m) 1 (by norm_num)).value.continuous.rpow_const
    (fun _=>Or.inr hp.le)
  have hK : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Fin m→ℝ) 2)
    intro y hy
    have hn : ¬‖y‖≤2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)] at hn
    push_neg at hn
    obtain ⟨j,hj⟩ := hn
    have hj' : 2*1≤|y j| := by simpa [Real.norm_eq_abs] using hj.le
    have he := actual_euclidean_cutoff_support (d:=Fin m) 1 (by norm_num) y ⟨j,hj'⟩
    simp [f,he,Real.zero_rpow hp.ne']
  have hn : 0≤f := fun y=>Real.rpow_nonneg (actual_euclidean_cutoff_bounds 1 (by norm_num) y).1 _
  have h0 : f 0≠0 := by
    have he := actual_euclidean_cutoff_one (d:=Fin m) 1 (by norm_num) 0 (by simp)
    simp [f,he]
  exact hC.integral_pos_of_hasCompactSupport_nonneg_nonzero hK hn h0

theorem actual_mixed_main_energy_factor (m r : ℕ) (hr : r≤m) (ε p s : ℝ) (hε : 0<ε) :
    (∫ z,‖actualMixedMain m r hr ε p s hε z‖^p)=
      (∫ x : ℝ×ℝ,actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x+
        s • actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x)^p)*actualTransverseCutoffMass m p := by
  let W := actualTransverseDegreeSet m r hr
  let i := Fin.castAdd m (0:Fin 2)
  let j := Fin.castAdd m (1:Fin 2)
  let P (x : ℝ×ℝ) := actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x+
        s • actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x)^p
  let η (y : Fin m→ℝ) := (actualEuclideanCutoff 1 (by norm_num)).value y
  have hh := actual_transverse_degree_planes m r hr
  dsimp only at hh
  have he (z : (Fin 2→ℝ)×(Fin m→ℝ)) :
      ‖actualMixedMain m r hr ε p s hε z‖^p=P (actualPlanarCoordinates z.1)*(η z.2)^p := by
    have hη := (actual_euclidean_cutoff_bounds 1 (by norm_num) z.2).1
    unfold actualMixedMain
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hη,actual_transverse_embed_norm i j W hh.1 hh.2.1]
    have hR : 0≤actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) (actualPlanarCoordinates z.1)+
      s • actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) (actualPlanarCoordinates z.1)) := Real.sqrt_nonneg _
    rw [Real.mul_rpow hη hR]
    dsimp [P,η]
    ring
  simp_rw [he]
  change (∫ z : (Fin 2→ℝ)×(Fin m→ℝ),P (actualPlanarCoordinates z.1)*η z.2^p ∂(volume:Measure (Fin 2→ℝ)).prod volume)=_
  rw [integral_prod_mul (fun x=>P (actualPlanarCoordinates x)) (fun y=>η y^p),actual_planar_coordinate_integral P]
  rfl

#print axioms IwaniecMartin.actual_mixed_fin_equiv_formula
#print axioms IwaniecMartin.actual_mixed_fin_integral
#print axioms IwaniecMartin.actual_fixed_product_transverse_dilation
#print axioms IwaniecMartin.actual_transverse_cutoff_mass_pos
#print axioms IwaniecMartin.actual_mixed_main_energy_factor
end IwaniecMartin
