import CircumradiusPerronCriticalShift
import CircumradiusDirichletPositiveDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 3200000 in
theorem physical_critical_quadratic_domain_mode (D : Set E) (hO : IsOpen D) (hC : Convex ℝ D)
    (hK : IsCompact (closure D)) (hN : D.Nonempty) (hQuad : HasPhysicalQuadraticBoundary D)
    (c : E) (hMin : ∀ d,enclosingRadiusAt (closure D) c≤enclosingRadiusAt (closure D) d) :
    ∃ u : E→ℝ, ContinuousOn u (closure D) ∧ (∀ x∈D,0<u x) ∧
      (∀ x∈closure D,x∉D → u x=0) ∧
      LargestHessianViscositySolution D ((Real.pi/(2*enclosingRadiusAt (closure D) c))^2) u := by
  classical
  let R := enclosingRadiusAt (closure D) c
  let K := Real.pi/(2*R)
  have hR : 0<R := positive_circumradius D hO hK hN c
  have hKp : 0<K := by dsimp [K]; positivity
  have hKR : K*R=Real.pi/2 := by dsimp [K]; field_simp [hR.ne']
  have hIn (x : E) (hx : x∈closure D) : ‖x-c‖≤R :=
    enclosingRadiusAt_upper (closure D) hK (hN.mono subset_closure) c x hx
  let k := fun n : ℕ=>K*(1-gaugeExhaustionParameter n)
  have hk (n : ℕ) : 0<k n := mul_pos hKp (sub_pos.mpr (gaugeExhaustionParameter_lt_one n))
  have hkK (n : ℕ) : k n<K := by
    dsimp [k]
    nlinarith only [mul_pos hKp (gaugeExhaustionParameter_pos n)]
  have hkR (n : ℕ) : k n*R<Real.pi/2 := by
    rw [←hKR]
    exact mul_lt_mul_of_pos_right (hkK n) hR
  have hkLim : Tendsto k atTop (𝓝 K) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub gaugeExhaustionParameter_tendsto
    simpa [k] using (tendsto_const_nhds (x:=K)).mul h
  have hμlim : Tendsto (fun n=>k n^2) atTop (𝓝 (K^2)) := hkLim.pow 2
  choose U β hUC hUBd hMax hβP hβ1 hUP hTrace hSol hBar using
    (fun n=>physicalPerron_normalized_solution D hO hC hK hN hQuad c R (k n) hR (hk n) (hkR n) hIn)
  have hConc (n : ℕ) : ConcaveOn ℝ D (U n) :=
    largest_hessian_super_concave D hO hC _ (sq_nonneg _) (U n)
      ((hUC n).mono subset_closure).lowerSemicontinuousOn (hUP n) (hSol n).1
  have hGe (n : ℕ) : ∀ x∈closure D,β n≤U n x :=
    positive_mode_ge_boundary D hO hK hN _ _ (sq_pos_of_pos (hk n)) _
      (hUC n) (hUP n) (hTrace n) (hSol n).1
  obtain ⟨L,u,hL,hLt,huBd,hlim⟩ := bounded_pointwise_cluster U hUBd
  letI : L.NeBot := hL
  have hloc0 := eventual_local_lipschitz_from_concavity D hO (fun _=>D) U hUBd hConc
    (fun C _ hsub=>.of_forall fun _=>hsub)
  have hloc (x : E) (hx : x∈D) : ∃ r : ℝ, ∃ C : ℝ≥0, 0<r ∧ ball x r⊆D ∧
      ∀ᶠ i in L, LipschitzOnWith C (U i) (ball x r) := by
    obtain ⟨r,C,hr,hsub,hLx⟩ := hloc0 x hx
    exact ⟨r,C,hr,hsub,hLx.filter_mono hLt⟩
  obtain ⟨huC,huniform⟩ := uniform_compact_limit_of_eventual_local_lipschitz L D U u
    (fun x _=>hlim x) hloc
  have hDC (C : Set E) (hCC : IsCompact C) (hCD : C⊆D) :
      ∀ᶠ i in L, C⊆D ∧ ContinuousOn (U i) C :=
    .of_forall fun i=>⟨hCD,(hUC i).mono (hCD.trans subset_closure)⟩
  have huS : LargestHessianViscositySolution D (K^2) u := ⟨
    actual_viscosity_super_stable L D hO (fun _=>D) U u _ _ (hμlim.mono_left hLt)
      huC hDC huniform (.of_forall fun i=>(hSol i).1),
    actual_viscosity_sub_stable L D hO (fun _=>D) U u _ _ (hμlim.mono_left hLt)
      huC hDC huniform (.of_forall fun i=>(hSol i).2)⟩
  obtain ⟨z,hz⟩ := hN
  have hB (x : E) (hx : x∈D) : ‖x-z‖≤R+‖c-z‖ := by
    calc
      ‖x-z‖ = ‖(x-c)+(c-z)‖ := by congr 1;abel
      _ ≤ ‖x-c‖+‖c-z‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (hIn x (subset_closure hx)) _
  obtain ⟨m,hm,hE⟩ := center_value_uniformly_positive hO hz (R+‖c-z‖)
    (by positivity) hB (fun _=>D) U (fun _=>Subset.rfl) (fun C _ hsub=>.of_forall fun _=>hsub)
    hMax (fun n x=>(hUBd n x).1) hConc
  have huz : 0<u z := hm.trans_le (ge_of_tendsto (hlim z) (hE.filter_mono hLt))
  have huConc : ConcaveOn ℝ D u :=
    concavity_survives_exhaustion L D hC (fun _=>D) U u hConc (fun x _=>hlim x)
      (fun x hx=>.of_forall fun _=>hx)
  have huP : ∀ x∈D,0<u x :=
    positive_at_all_interior_of_positive_at_one hO u huConc (fun x _=>(huBd x).1) hz huz
  have hProper : D≠univ := by
    intro h
    obtain ⟨e,he⟩ : ∃ e : E,‖e‖=1 := physical_mode_unit_direction
    let y := c+(R+1) • e
    have hy : y∈D := h.symm ▸ mem_univ y
    have hnorm : ‖y-c‖=R+1 := by
      dsimp [y]
      rw [show c+(R+1) • e-c=(R+1) • e by abel,norm_smul,he,mul_one,
        Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hh := hIn y (subset_closure hy)
    rw [hnorm] at hh
    linarith
  have hFr : (frontier D).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hh
    rcases frontier_eq_empty_iff.mp hh with h|h
    · exact (show D.Nonempty from ⟨z,hz⟩).ne_empty h
    · exact hProper h
  obtain ⟨y₀,hy₀⟩ := hFr
  rw [hO.frontier_eq] at hy₀
  let B := u y₀
  have hβLim : Tendsto β L (𝓝 B) :=
    (hlim y₀).congr (fun i=>hTrace i y₀ hy₀.1 hy₀.2)
  have hB0 : 0≤B := (huBd y₀).1
  have huGe (y : E) (hy : y∈closure D) : B≤u y :=
    le_of_tendsto_of_tendsto hβLim (hlim y) (.of_forall fun i=>hGe i y hy)
  have huTrace (y : E) (hy : y∈closure D) (hyD : y∉D) : u y=B := by
    exact tendsto_nhds_unique ((hlim y).congr (fun i=>hTrace i y hy hyD)) hβLim
  have hBzero : B=0 := le_antisymm
    (critical_positive_trace_impossible D hO hC hK ⟨z,hz⟩ c hMin _ _ (sq_pos_of_pos hKp)
      rfl u huC (fun x hx=>⟨huGe x (subset_closure hx),(huBd x).2⟩) huS.1) hB0
  have hBound (q : E→ℝ) (a : ℝ) (ha : 0<a) (hq : ContDiff ℝ 2 q)
      (hq0 : ∀ z∈closure D,0≤q z)
      (hqD : ∀ z e : E,‖e‖=1 → deriv (deriv (fun t : ℝ=>q (z+t • e))) 0= -a)
      (y : E) (hy : y∈closure D) : u y≤B+K^2/a*q y := by
    have hlim' : Tendsto (fun i=>β i+K^2/a*q y) L (𝓝 (B+K^2/a*q y)) :=
      hβLim.add tendsto_const_nhds
    apply le_of_tendsto_of_tendsto (hlim y) hlim'
    apply Filter.Eventually.of_forall
    intro i
    have h1 := hBar i q a ha hq hq0 hqD y hy
    have h2 : k i^2≤K^2 := pow_le_pow_left₀ (hk i).le (hkK i).le _
    exact h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h2 ha.le) (hq0 y hy)) _)
  refine ⟨u,?_,huP,fun y hy hyD=> (huTrace y hy hyD).trans hBzero,huS⟩
  intro y hy
  by_cases hyD : y∈D
  · exact ((huC y hyD).continuousAt (hO.mem_nhds hyD)).continuousWithinAt
  · obtain ⟨q,a,ha,hq,hqy,hq0,hqD⟩ := hQuad y hy hyD
    rw [ContinuousWithinAt,huTrace y hy hyD,hBzero]
    have hT : Tendsto (fun z=>K^2/a*q z) (𝓝[closure D] y) (𝓝 0) := by
      have ht : Continuous (fun z=>K^2/a*q z) := continuous_const.mul hq.continuous
      simpa [hqy] using ((ht.continuousAt (x:=y)).continuousWithinAt (s:=closure D)).tendsto
    apply squeeze_zero' (.of_forall fun z=>(huBd z).1) _ hT
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [hBzero] using hBound q a ha hq hq0 hqD z hz

#print axioms physical_critical_quadratic_domain_mode
end
end Circumradius
