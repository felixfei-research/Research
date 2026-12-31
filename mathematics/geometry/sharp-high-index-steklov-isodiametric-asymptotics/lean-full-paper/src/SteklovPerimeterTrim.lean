import SteklovGraphLengthBounds
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000

def steklovPerimeter (Ω : Set Plane) : ℝ := (Measure.hausdorffMeasure (X:=Plane) 1 (frontier Ω)).toReal

theorem steklov_roof_mirror_graph (K : DiameterAlignedBody) {I : Set ℝ} (hI : I⊆Icc (0:ℝ) 1) :
    actualDiameterMirror '' (euclideanGraph K.floor '' I)=euclideanGraph K.actualMirroredBody.roof '' I := by
  have H (x : ℝ) (hx : x∈I) : actualDiameterMirror (euclideanGraph K.floor x)=euclideanGraph K.actualMirroredBody.roof x := by
    change planeCart x (-K.floor x)=planeCart x (K.actualMirroredBody.roof x)
    rw [K.actual_mirrored_roof_eq (hI hx)]
  ext z;constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(H x hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,H x hx⟩

theorem steklov_perimeter_le_roofs (K : DiameterAlignedBody) :
    steklovPerimeter K.carrier≤steklovGraphLength K.roof (Icc 0 1)+
      steklovGraphLength K.actualMirroredBody.roof (Icc 0 1) := by
  unfold steklovPerimeter steklovGraphLength
  rw [K.actual_frontier_eq_two_full_graphs]
  have H := steklov_roof_mirror_graph K (I:=Icc 0 1) Subset.rfl
  rw [←H,actualDiameterMirror.isometry.hausdorffMeasure_image (Or.inl zero_le_one)]
  have hF1 := (steklov_roof_graph_finite K (I:=Icc 0 1) Subset.rfl).ne
  have hF2 := (steklov_roof_graph_finite K.actualMirroredBody (I:=Icc 0 1) Subset.rfl).ne
  rw [←H,actualDiameterMirror.isometry.hausdorffMeasure_image (Or.inl zero_le_one)] at hF2
  rw [←ENNReal.toReal_add hF1 hF2]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.mpr hF1,lt_top_iff_ne_top.mpr hF2⟩).ne (measure_union_le _ _)

theorem steklov_perimeter_pos (K : DiameterAlignedBody) : 0<steklovPerimeter K.carrier := by
  have H : euclideanX '' (euclideanGraph K.roof '' Icc 0 1)=Icc 0 1 := by
    simp [Set.image_image,euclideanX_euclideanGraph]
  have H1:=euclideanX_lipschitz.hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one (euclideanGraph K.roof '' Icc 0 1)
  rw [H,ENNReal.coe_one,ENNReal.rpow_one,one_mul,hausdorffMeasure_real,Real.volume_Icc] at H1
  norm_num at H1
  have hSub : euclideanGraph K.roof '' Icc 0 1⊆frontier K.carrier := by
    rintro _ ⟨x,hx,rfl⟩;exact K.roof_mem_actual_frontier hx
  have H2:=H1.trans (measure_mono hSub)
  exact ENNReal.toReal_pos (zero_lt_one.trans_le H2).ne' K.actual_frontier_hausdorff_measure_finite.ne

def steklovTrimSeq (n : ℕ) : ℝ := 1/((n:ℝ)+3)

theorem steklov_trim_pos (n : ℕ) : 0<steklovTrimSeq n := by unfold steklovTrimSeq;positivity
theorem steklov_trim_small (n : ℕ) : steklovTrimSeq n<1/2 := by
  unfold steklovTrimSeq
  apply (div_lt_iff₀ (by positivity)).2
  have H : 0≤(n:ℝ):=by positivity
  linarith
theorem steklov_trim_antitone : Antitone steklovTrimSeq := by
  intro n m h
  unfold steklovTrimSeq
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right h 3)

theorem steklov_trim_union :
    (⋃ n : ℕ,Icc (steklovTrimSeq n) (1-steklovTrimSeq n))=Ioo (0:ℝ) 1 := by
  ext x;constructor
  · rintro h
    obtain ⟨n,hn⟩:=mem_iUnion.mp h
    exact ⟨(steklov_trim_pos n).trans_le hn.1,hn.2.trans_lt (by linarith [steklov_trim_pos n])⟩
  · intro hx
    obtain ⟨N,hN⟩:=exists_nat_gt (max (1/x) (1/(1-x)))
    refine mem_iUnion.mpr ⟨N,?_⟩
    have hNX:1/x<(N:ℝ):=(le_max_left _ _).trans_lt hN
    have hNY:1/(1-x)<(N:ℝ):=(le_max_right _ _).trans_lt hN
    have Hx:1< (N:ℝ)*x:=(div_lt_iff₀ hx.1).mp hNX
    have Hy:1< (N:ℝ)*(1-x):=(div_lt_iff₀ (sub_pos.mpr hx.2)).mp hNY
    have hD:0<(N:ℝ)+3:=by positivity
    change 1/((N:ℝ)+3)≤x ∧ x≤1-1/((N:ℝ)+3)
    exact ⟨(div_le_iff₀ hD).2 (by nlinarith only [Hx,hx.1]),by
      have H := (div_le_iff₀ hD).2 (show 1≤(1-x)*((N:ℝ)+3) by nlinarith only [Hy,hx.2])
      linarith⟩

theorem steklov_roof_open_length_eq (K : DiameterAlignedBody) :
    Measure.hausdorffMeasure (X:=Plane) 1 (euclideanGraph K.roof '' Ioo 0 1)=
      Measure.hausdorffMeasure (X:=Plane) 1 (euclideanGraph K.roof '' Icc 0 1) := by
  let μ:=Measure.hausdorffMeasure (X:=Plane) 1
  letI := Measure.noAtoms_hausdorff Plane one_pos
  have h : Icc (0:ℝ) 1=Ioo 0 1∪({0,1}:Set ℝ) := by
    ext t;constructor
    · intro ht
      rcases ht.1.eq_or_lt with h|h
      · exact Or.inr (Or.inl h.symm)
      · rcases ht.2.eq_or_lt with e|e
        · exact Or.inr (Or.inr e)
        · exact Or.inl ⟨h,e⟩
    · rintro (ht|ht)
      · exact ⟨ht.1.le,ht.2.le⟩
      · simp only [mem_insert_iff,mem_singleton_iff] at ht
        rcases ht with rfl|rfl <;> norm_num
  apply le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self))
  rw [h,image_union]
  have H:=measure_union_le (μ:=μ) (euclideanGraph K.roof '' Ioo 0 1) (euclideanGraph K.roof '' ({0,1}:Set ℝ))
  have H0 : μ (euclideanGraph K.roof '' ({0,1}:Set ℝ))=0 := by
    rw [image_insert_eq,image_singleton,show ({euclideanGraph K.roof 0,euclideanGraph K.roof 1}:Set Plane)=
       {euclideanGraph K.roof 0}∪{euclideanGraph K.roof 1} by ext z;simp [or_comm]]
    apply le_antisymm _ (zero_le _)
    exact (measure_union_le _ _).trans_eq (by rw [measure_singleton,measure_singleton,zero_add])
  rw [H0,add_zero] at H
  exact H

theorem steklov_roof_trim_length_limit (K : DiameterAlignedBody) :
    Tendsto (fun n=>steklovGraphLength K.roof (Icc (steklovTrimSeq n) (1-steklovTrimSeq n))) atTop
      (𝓝 (steklovGraphLength K.roof (Icc 0 1))) := by
  let μ:=Measure.hausdorffMeasure (X:=Plane) 1
  let S n:=euclideanGraph K.roof '' Icc (steklovTrimSeq n) (1-steklovTrimSeq n)
  have hMon : Monotone S := fun n m h=>image_mono (Icc_subset_Icc (steklov_trim_antitone h) (sub_le_sub_left (steklov_trim_antitone h) 1))
  have H:=tendsto_measure_iUnion_atTop (μ:=μ) hMon
  have hU : (⋃ n,S n)=euclideanGraph K.roof '' Ioo 0 1 := by
    unfold S
    rw [←image_iUnion,steklov_trim_union]
  rw [hU,steklov_roof_open_length_eq] at H
  exact (ENNReal.continuousAt_toReal (steklov_roof_graph_finite K (I:=Icc 0 1) Subset.rfl).ne).tendsto.comp H

theorem steklov_trimmed_perimeter_approx (K : DiameterAlignedBody) {ε : ℝ} (hε : 0<ε) :
    ∃ e : ℝ,0<e ∧ e<1/2 ∧ steklovPerimeter K.carrier-ε<
      steklovGraphLength K.roof (Icc e (1-e))+steklovGraphLength K.actualMirroredBody.roof (Icc e (1-e)) := by
  have H:=(steklov_roof_trim_length_limit K).add (steklov_roof_trim_length_limit K.actualMirroredBody)
  have hL : steklovPerimeter K.carrier-ε<
     steklovGraphLength K.roof (Icc 0 1)+steklovGraphLength K.actualMirroredBody.roof (Icc 0 1):=
    (sub_lt_self _ hε).trans_le (steklov_perimeter_le_roofs K)
  obtain ⟨N,hN⟩:=eventually_atTop.1 ((tendsto_order.1 H).1 _ hL)
  exact ⟨steklovTrimSeq N,steklov_trim_pos _,steklov_trim_small _,hN N le_rfl⟩
#print axioms steklov_perimeter_pos
#print axioms steklov_trimmed_perimeter_approx
end SharpSteklov
