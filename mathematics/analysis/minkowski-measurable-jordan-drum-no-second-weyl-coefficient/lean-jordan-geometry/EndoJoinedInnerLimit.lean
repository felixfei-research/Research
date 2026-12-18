import EndoGeometricInnerTube
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BigOperators

theorem actual_body_compact {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    IsCompact (assembledClosed D q A) := by
  let p := terminalPoint D q
  obtain ⟨N,hN⟩ := eventually_atTop.mp (assembled_tails_in_ball hD hD₂ q hq A 1 zero_lt_one)
  let C : Set Plane := (⋃ n : Fin N, rect (originX D q n.val) 0
    (boxX D q n.val+interGap D q n.val) (boxY D q n.val)) ∪ closedBall p 1
  have hC : IsCompact C :=
    (isCompact_iUnion fun i : Fin N => isCompact_Icc.prod isCompact_Icc).union (isCompact_closedBall _ _)
  apply hC.of_isClosed_subset (actual_assembled_isClosed hD hD₂ q hq A)
  rintro z (hz|hz)
  · exact Or.inr (by obtain rfl : z=p := hz; simp)
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    by_cases e : n<N
    · exact Or.inl (mem_iUnion.mpr ⟨⟨n,e⟩,assembledBlock_contained D (by linarith) q n (A n) hn⟩)
    · exact Or.inr (ball_subset_closedBall (hN n (Nat.le_of_not_gt e) hn))

theorem placedRoomTube_subset_closed (D : ℝ) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) :
    placedRoomTube D q A ε ⊆ assembledClosed D q A := by
  intro z hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  exact interior_subset (openRoomAt_subdomain k hk.1)

theorem joined_room_tube_abs_error {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) {ε : ℝ} (he : 0<ε) :
    |(volume (innerTube (assembledDomain D q A) ε)).toReal -
       (volume (placedRoomTube D q A ε)).toReal| ≤ ε*(16*totalWindowBudget D q) := by
  let U := innerTube (assembledDomain D q A) ε
  let P := placedRoomTube D q A ε
  let R := totalWindowBudget D q
  have hR : 0≤R := totalWindowBudget_nonneg D q
  have hfin : volume (assembledClosed D q A) ≠ ⊤ := (actual_body_compact hD hD₂ q hq A).measure_ne_top
  have hU : volume U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (fun _ hz => interior_subset hz.1))
  have hP : volume P ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (placedRoomTube_subset_closed D q A ε))
  have ub : volume U ≤ volume P + ENNReal.ofReal (ε*(16*R)) :=
    (actual_joined_tube_upper D q A ε).trans (add_le_add_left (actual_passage_tube_budget (by linarith) q A he) _)
  have lb : volume P ≤ volume U + ENNReal.ofReal (ε*(8*R)) :=
    calc
      _ ≤ volume (U ∪ (P \ U)) := measure_mono (by
        intro p hp
        by_cases h : p∈U
        · exact Or.inl h
        · exact Or.inr ⟨hp,h⟩)
      _ ≤ volume U + volume (P \ U) := measure_union_le _ _
      _ ≤ _ := add_le_add_left (actual_loss_budget hD hD₂ q hq A he.le) _
  apply abs_le.mpr
  have hUb := (ENNReal.toReal_le_toReal hU (ENNReal.add_ne_top.mpr ⟨hP,ENNReal.ofReal_ne_top⟩)).mpr ub
  have hLb := (ENNReal.toReal_le_toReal hP (ENNReal.add_ne_top.mpr ⟨hU,ENNReal.ofReal_ne_top⟩)).mpr lb
  rw [ENNReal.toReal_add hP ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at hUb
  rw [ENNReal.toReal_add hU ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at hLb
  change -(ε*(16*R))≤(volume U).toReal-(volume P).toReal ∧
    (volume U).toReal-(volume P).toReal≤ε*(16*R)
  constructor <;> linarith [mul_nonneg he.le hR]

theorem actual_joined_inner_tube_limit {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    Tendsto (fun ε : ℝ => ε^(D-2)*(volume (innerTube (assembledDomain D q A) ε)).toReal)
      (𝓝[>] 0) (𝓝 (tubeLimitConstant D)) := by
  let F := fun ε : ℝ => ε^(D-2)*(volume (innerTube (assembledDomain D q A) ε)).toReal
  let G := fun ε : ℝ => ε^(D-2)*(volume (placedRoomTube D q A ε)).toReal
  let R := totalWindowBudget D q
  have HG : Tendsto G (𝓝[>] 0) (𝓝 (tubeLimitConstant D)) :=
    actual_placed_room_tube_limit hD hD₂ q A
  have HC : Tendsto (fun ε : ℝ => ε^(D-1)*(16*R)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => ε^(D-1)) :=
      Real.continuous_rpow_const (by linarith)
    simpa [Real.zero_rpow (show D-1≠0 by linarith)] using
      (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>](0:ℝ) ≤ 𝓝 0)).mul_const (16*R)
  have HD : Tendsto (fun ε => F ε - G ε) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ HC
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0<ε)
    have hE := joined_room_tube_abs_error hD hD₂ q hq A he
    have hpos := Real.rpow_nonneg he.le (D-2)
    simp only [F,G,←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
    calc
      _ ≤ ε^(D-2)*(ε*(16*R)) := mul_le_mul_of_nonneg_left hE hpos
      _ = _ := by rw [← mul_assoc,← Real.rpow_add_one he.ne']; congr 2; ring
  simpa only [sub_add_cancel,zero_add] using HD.add HG

#print axioms actual_joined_inner_tube_limit
end EndoJordan
