import GinibreEdgeStripDiagonal

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

theorem edgeNormalEnvelope_tail_formula (a U : ℝ) (ha : Real.sqrt 2 < a) :
    edgeNormalEnvelope a (Ioi U) =
      ENNReal.ofReal ((bulkPositiveBound a 2)⁻¹ * (2*(a-Real.sqrt 2))⁻¹ *
        Real.exp (-2*(a-Real.sqrt 2)*U)) := by
  have hβ : 0 < 2*(a-Real.sqrt 2) := by linarith
  have hβ' : -2*(a-Real.sqrt 2) < 0 := by linarith
  have hc : 0 < bulkPositiveBound a 2 := Real.exp_pos _
  have hs (u : ℝ) : 0 ≤ (bulkPositiveBound a 2)⁻¹ * Real.exp (-2*(a-Real.sqrt 2)*u) :=
    mul_nonneg (inv_nonneg.mpr hc.le) (Real.exp_pos _).le
  unfold edgeNormalEnvelope
  rw [withDensity_apply _ measurableSet_Ioi,← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi hβ' U).const_mul _) (Eventually.of_forall hs),
    integral_const_mul,integral_exp_mul_Ioi hβ']
  congr 1
  rw [show -2*(a-√2) = -(2*(a-√2)) by ring,div_neg]
  simp only [neg_div,neg_neg]
  ring

lemma edgeNormalEnvelope_Ici (a U : ℝ) :
    edgeNormalEnvelope a (Ici U) = edgeNormalEnvelope a (Ioi U) := by
  unfold edgeNormalEnvelope
  rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm : (Ici U : Set ℝ) =ᵐ[volume] Ioi U)]

/-- Classical, unmarked GUE Hermite trace/tail input in the exact scaled coordinate.
No marked probabilities or wall-model estimates enter this input. -/
structure EdgeHermiteStripInput (s : ℝ) : Prop where
  traceBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in (atTop : Filter ℕ),
    edgeUnmarkedDiagMeasure n (Ici s) ≤ ENNReal.ofReal B
  traceTail : ∀ ε > (0 : ℝ), ∃ W ≥ s, ∀ᶠ n in (atTop : Filter ℕ),
    edgeUnmarkedDiagMeasure n (Ioi W) ≤ ENNReal.ofReal ε

def edgeStrip (s : ℝ) : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici s
def edgeStripWindow (s U V : ℝ) : Set (ℝ × ℝ) := Icc 0 U ×ˢ Icc s V

theorem edgeStrip_diag_noescape (a s : ℝ) (ha : Real.sqrt 2 < a) (H : EdgeHermiteStripInput s)
    (ε : ℝ) (he : 0 < ε) :
    ∃ U ≥ 0, ∃ V ≥ s, ∀ᶠ n in (atTop : Filter ℕ),
      edgeDiagMeasure n a (edgeStrip s \ edgeStripWindow s U V) ≤ ENNReal.ofReal ε := by
  obtain ⟨B,hB,hmass⟩ := H.traceBound
  let c := (bulkPositiveBound a 2)⁻¹ * (2*(a-Real.sqrt 2))⁻¹
  have hc : 0 < c := mul_pos (inv_pos.mpr (Real.exp_pos _)) (inv_pos.mpr (by linarith))
  let b := -2*(a-Real.sqrt 2)
  have hb : b < 0 := by unfold b; linarith
  have hnormal : Tendsto (fun U : ℝ => c * Real.exp (b*U) * B) atTop (𝓝 0) := by
    have hf : Tendsto (fun U : ℝ => b*U) atTop atBot := by
      have hi : Tendsto (fun U : ℝ => -b*U) atTop atTop :=
        tendsto_id.const_mul_atTop (neg_pos.2 hb)
      simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp hi
    simpa using (((Real.tendsto_exp_atBot.comp hf).const_mul c).mul_const B)
  have hlarge := (hnormal.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity))).and
    (eventually_ge_atTop (0:ℝ))
  obtain ⟨U,hUε,hU⟩ := hlarge.exists
  obtain ⟨V,hV,hVε⟩ := H.traceTail (ε/(2*c)) (by positivity)
  refine ⟨U,hU,V,hV,?_⟩
  filter_upwards [hmass,hVε] with n hn hnv
  have hset : edgeStrip s \ edgeStripWindow s U V ⊆
      (Ioi U ×ˢ Ici s) ∪ (Ici 0 ×ˢ Ioi V) := by
    rintro x ⟨hx,hout⟩
    have h0 : 0 ≤ x.1 := hx.1
    have hs : s ≤ x.2 := hx.2
    by_cases hu : U < x.1
    · exact Or.inl ⟨hu,hs⟩
    · have hv : V < x.2 := by
        by_contra hv
        push_neg at hv
        exact hout ⟨⟨h0,le_of_not_gt hu⟩,⟨hs,hv⟩⟩
      exact Or.inr ⟨h0,hv⟩
  have hnormalSet : Ioi U ⊆ Ici (0:ℝ) := fun x hx => hU.trans (le_of_lt hx)
  have htail1 := edge_supercritical_diag_rectangle n a ha (Ioi U) (Ici s)
    measurableSet_Ioi measurableSet_Ici hnormalSet
  have htail2 := edge_supercritical_diag_rectangle n a ha (Ici 0) (Ioi V)
    measurableSet_Ici measurableSet_Ioi (Subset.rfl)
  have h1 : edgeDiagMeasure n a (Ioi U ×ˢ Ici s) ≤ ENNReal.ofReal (ε/2) := by
    refine htail1.trans ((mul_le_mul_left' hn _).trans ?_)
    rw [edgeNormalEnvelope_tail_formula a U ha,← ENNReal.ofReal_mul (by
      change 0 ≤ c*Real.exp (b*U)
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    change c * Real.exp (b*U) * B ≤ ε/2
    exact hUε.le
  have h2 : edgeDiagMeasure n a (Ici 0 ×ˢ Ioi V) ≤ ENNReal.ofReal (ε/2) := by
    refine htail2.trans ((mul_le_mul_left' hnv _).trans ?_)
    rw [edgeNormalEnvelope_Ici,edgeNormalEnvelope_tail_formula a 0 ha]
    simp only [mul_zero,Real.exp_zero,mul_one]
    change ENNReal.ofReal c * ENNReal.ofReal (ε/(2*c)) ≤ ENNReal.ofReal (ε/2)
    rw [← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    exact le_rfl
  calc
    _ ≤ edgeDiagMeasure n a ((Ioi U ×ˢ Ici s) ∪ (Ici 0 ×ˢ Ioi V)) := measure_mono hset
    _ ≤ edgeDiagMeasure n a (Ioi U ×ˢ Ici s) + edgeDiagMeasure n a (Ici 0 ×ˢ Ioi V) :=
      measure_union_le _ _
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)

#print axioms edgeStrip_diag_noescape
end
end GinibreWall
