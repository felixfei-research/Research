import ASEP1DInitialRayGridTight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem actualRank_gridTight_all (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤):
    asepAllHorizonGridTight (pathLaw S ρ hρ hρ1 p hp) (fun t ω=>(actualOrderRank S ω t:ℝ)):=by
  by_cases hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b
  · have hControl:=rankControlAll_exists S p hp hS hgen hdiv L (by omega) hZ 1 (by norm_num)
    exact actualRank_gridTight_general ρ hρ hρ1 S p hp 1 (by norm_num) hControl hS hsym L hL hZ hpos
  · have hNear:=generating_singleLength_nearest S p hS hgen hdiv
    have hZero:=nearest_rankZeroAllAE S hS ρ hρ hρ1 p hp hpos hNear
    intro ε he ζ hz
    refine ⟨1,by decide,?_⟩
    intro m hm
    apply Eventually.of_forall
    intro T
    have H:(pathLaw S ρ hρ hρ1 p hp) (actualPalmScaledGridModulusEvent (fun t ω=>(actualOrderRank S ω t:ℝ)) T m ε)=0:=by
      apply measure_congr (t:=∅) ?_ |>.trans measure_empty
      filter_upwards [hZero] with ω hω
      apply propext
      constructor
      · rintro ⟨j,t,ht,hh⟩
        simp only [hω,Int.cast_zero,sub_self,abs_zero] at hh
        exact False.elim (not_lt_of_ge (by positivity:0≤ε*Real.sqrt (T:ℝ)) hh)
      · intro h;exact False.elim h
    rw [H]
    exact zero_le _
theorem genericGridTight_add {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X Y:NNReal→Ω→ℝ)
    (hX:asepAllHorizonGridTight μ X) (hY:asepAllHorizonGridTight μ Y):
    asepAllHorizonGridTight μ (fun t ω=>X t ω+Y t ω):=by
  intro ε he ζ hz
  by_cases hζ:ζ=⊤
  · exact ⟨1,by decide,fun _ _=>Eventually.of_forall fun _=>hζ ▸ le_top⟩
  let δ:=ENNReal.ofReal (ζ.toReal/2)
  have hδ:0<δ:=ENNReal.ofReal_pos.mpr (by have H:=ENNReal.toReal_pos hz.ne' hζ;positivity)
  obtain ⟨m1,hm1,H1⟩:=hX (ε/2) (by positivity) δ hδ
  obtain ⟨m2,hm2,H2⟩:=hY (ε/2) (by positivity) δ hδ
  refine ⟨max m1 m2,hm1.trans_le (le_max_left _ _),?_⟩
  intro m hm
  filter_upwards [H1 m ((le_max_left _ _).trans hm),H2 m ((le_max_right _ _).trans hm)] with T h1 h2
  apply (genericScaledGrid_add μ X Y T m ε).trans
  apply (add_le_add h1 h2).trans
  unfold δ
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_halves,ENNReal.ofReal_toReal hζ]
theorem genericGridTight_transfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X Y:NNReal→Ω→ℝ)
    (hY:asepAllHorizonGridTight μ Y) (hP:∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ (actualPalmScaledPathDifferenceEvent X Y T ε)) atTop (𝓝 0)):
    asepAllHorizonGridTight μ X:=by
  intro ε he ζ hz
  by_cases hζ:ζ=⊤
  · exact ⟨1,by decide,fun _ _=>Eventually.of_forall fun _=>hζ ▸ le_top⟩
  let δ:=ENNReal.ofReal (ζ.toReal/2)
  have hδ:0<δ:=ENNReal.ofReal_pos.mpr (by have H:=ENNReal.toReal_pos hz.ne' hζ;positivity)
  obtain ⟨m,hm,H⟩:=hY (ε/2) (by positivity) δ hδ
  refine ⟨m,hm,?_⟩
  intro n hn
  filter_upwards [H n hn,(tendsto_order.1 (hP (ε/4) (by positivity))).2 δ hδ] with T h1 h2
  apply (actualPalmScaledGridModulusTransfer μ X Y T n ε).trans
  apply (add_le_add h1 h2.le).trans
  unfold δ
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_halves,ENNReal.ofReal_toReal hζ]
theorem actualPhysical_gridTight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    asepAllHorizonGridTight (pathLaw S ρ hρ hρ1 p hp) (fun t ω=>actualPhysicalCentered S ρ p ω t):=by
  let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
  apply genericGridTight_transfer (Y:=fun t ω=>actualRankInitialProxy S ρ a ω t)
  · exact genericGridTight_add _ _ _ (actualRank_gridTight_all ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen) (initialRay_gridTight S hS ρ hρ hρ1 p hp a)
  · exact actualPhysicalProxy_limit ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
#print axioms actualRank_gridTight_all
#print axioms genericGridTight_add
#print axioms genericGridTight_transfer
#print axioms actualPhysical_gridTight
end
end ASEP1D
