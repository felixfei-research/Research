import SmoothWave

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open VirasoroCollapse

def BasePath.JointSmooth {a b : SmoothLift} : BasePath a b → Prop
  | .nil _ => True
  | .step l rest => l.JointSmooth ∧ rest.JointSmooth

def CentralPath.JointSmooth {a b : CenterPoint} : CentralPath a b → Prop
  | .nil _ => True
  | .step l rest => l.JointSmooth ∧ rest.JointSmooth

theorem CentralPath.JointSmooth.castEnds {a b a' b' : CenterPoint}
    {P : CentralPath a b} (h : P.JointSmooth) (ha : a = a') (hb : b = b') :
    (P.castEnds ha hb).JointSmooth := by cases ha; cases hb; exact h

theorem CentralPath.JointSmooth.append {a b c : CenterPoint}
    {P : CentralPath a b} {Q : CentralPath b c} (h : P.JointSmooth) (g : Q.JointSmooth) :
    (P.append Q).JointSmooth := by
  induction P with
  | nil => exact g
  | step l r IH => exact ⟨h.1,IH h.2 g⟩

theorem CentralPath.JointSmooth.reverse {a b : CenterPoint}
    {P : CentralPath a b} (h : P.JointSmooth) : P.reverse.JointSmooth := by
  induction P with
  | nil => trivial
  | step l r IH =>
    have hr : l.reverse.singleton.JointSmooth := ⟨h.1.reverse,trivial⟩
    exact (IH h.2).append (hr.castEnds l.reverse_start l.reverse_finish)

theorem CentralPath.JointSmooth.shift {a b : CenterPoint}
    {P : CentralPath a b} (h : P.JointSmooth) (A : ℝ) : (P.shift A).JointSmooth := by
  induction P with
  | nil => trivial
  | step l r IH => exact ⟨h.1.shift A,IH h.2⟩

theorem CentralPath.JointSmooth.translate {a b : CenterPoint}
    {P : CentralPath a b} (h : P.JointSmooth) (ψ : SmoothLift) (A : ℝ) : (P.translate ψ A).JointSmooth := by
  induction P with
  | nil => trivial
  | step l r IH => exact ⟨(h.1.right ψ).shift A,IH h.2⟩

theorem CentralPath.JointSmooth.project {a b : CenterPoint}
    {P : CentralPath a b} (h : P.JointSmooth) : P.project.JointSmooth := by
  induction P with
  | nil => trivial
  | step l r IH => exact ⟨h.1.baseSmooth,IH h.2⟩

theorem BasePath.JointSmooth.horizontalLift {φ ψ : SmoothLift} {p : BasePath φ ψ}
    (hp : p.JointSmooth) (A s : ℝ) :
    ∃ B : ℝ, ∃ Q : CentralPath (φ,A) (ψ,B), Q.JointSmooth ∧ Q.length s = p.length s := by
  induction p generalizing A with
  | nil => exact ⟨A,.nil _,trivial,rfl⟩
  | step l tail IH =>
    let h := l.horizontal A
    obtain ⟨B,Q,hSmooth,hQ⟩ := IH hp.2 (h.A l.duration)
    refine ⟨B, ?_⟩
    have H : h.start = (l.lift 0,A) := by simp [h,CentralLeg.start,BaseLeg.horizontal]
    have Z : h.finish = (l.lift l.duration,h.A l.duration) := rfl
    let P : CentralPath h.start (_,B) := .step h (Q.castEnds Z.symm rfl)
    have hP : P.length s = l.length s + tail.length s := by
      change h.length s + (Q.castEnds Z.symm rfl).length s = _
      rw [CentralPath.castEnds_length, hQ, l.horizontal_sameLength A s]
    have hsP : P.JointSmooth := ⟨hp.1.horizontal A,hSmooth.castEnds Z.symm rfl⟩
    exact ⟨P.castEnds H rfl,hsP.castEnds H rfl,by rw [CentralPath.castEnds_length,hP]; rfl⟩

theorem CentralPath.three_jointSmooth (a b c : CentralLeg)
    (h₁ : a.finish = b.start) (h₂ : b.finish = c.start)
    (ha : a.JointSmooth) (hb : b.JointSmooth) (hc : c.JointSmooth) :
    (CentralPath.three a b c h₁ h₂).JointSmooth := by
  have ha' : a.singleton.JointSmooth := ⟨ha,trivial⟩
  have hb' : b.singleton.JointSmooth := ⟨hb,trivial⟩
  have hc' : c.singleton.JointSmooth := ⟨hc,trivial⟩
  exact ha'.append ((hb'.append (hc'.castEnds h₂.symm rfl)).castEnds h₁.symm rfl)

theorem smooth_standard_loop {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0<n) {s : ℝ}
    (h₀ : 0≤s) (hs : s<3/2) :
    ∃ P : CentralPath (SmoothLift.idLift,0) (SmoothLift.idLift,centralLoop d n),
      P.JointSmooth ∧ P.length s = loopLength hd n s := by
  let u := upLeg hd hn
  let c := angularLeg hd hn
  let w := u.reverse
  let a := u.horizontal 0
  let b := c.horizontal (a.A 1)
  let e := w.horizontal (b.A turn)
  have H₁ : a.finish = b.start := by
    apply Prod.ext
    · exact upLeg_join hd hn
    · simp [CentralLeg.start,CentralLeg.finish,b,BaseLeg.horizontal]
      rfl
  have H₂ : b.finish = e.start := by
    apply Prod.ext
    · change c.lift turn = u.lift (1-0)
      rw [sub_zero,angularLeg_closed hd hn,upLeg_join hd hn]
    · simp [CentralLeg.start,CentralLeg.finish,e,BaseLeg.horizontal]
      rfl
  have H₀ : a.start = (SmoothLift.idLift,0) := by
    apply Prod.ext
    · exact upLeg_start hd hn
    · simp [CentralLeg.start,a,BaseLeg.horizontal]
  have H₃ : e.finish = (SmoothLift.idLift,centralLoop d n) := by
    apply Prod.ext
    · change u.lift (1-1) = _
      rw [sub_self,upLeg_start hd hn]
    · change ((0+∫ t in (0:ℝ)..1,u.drift t)+∫ t in (0:ℝ)..turn,c.drift t)+
        (∫ t in (0:ℝ)..1,w.drift t) = _
      have h := reverse_drift_integral u
      change (∫ t in (0:ℝ)..1,w.drift t) = -(∫ t in (0:ℝ)..1,u.drift t) at h
      rw [h,angularLeg_increment hd hn]
      ring
  have ua := upLeg_jointSmooth hd hn
  have ca := angularLeg_jointSmooth hd hn
  refine ⟨(CentralPath.three a b e H₁ H₂).castEnds H₀ H₃,?_,?_⟩
  · exact (CentralPath.three_jointSmooth _ _ _ _ _ (ua.horizontal _) (ca.horizontal _)
      (ua.reverse.horizontal _)).castEnds H₀ H₃
  
  · rw [CentralPath.castEnds_length,CentralPath.three_length]
    change (u.horizontal 0).length s+(c.horizontal (a.A 1)).length s+
      (w.horizontal (b.A turn)).length s = _
    rw [u.horizontal_sameLength,c.horizontal_sameLength,w.horizontal_sameLength]
    have R : w.length s = u.length s := by
      let h := u.horizontal 0
      have J := h.reverse_sameLength s
      rw [u.horizontal_sameLength] at J
      have E : h.reverse.length s = w.length s := by
        unfold CentralLeg.length BaseLeg.length
        apply lintegral_congr
        intro t
        unfold CentralLeg.speed BaseLeg.baseSpeed
        have EQ : h.reverse.At t-h.reverse.base.drift t = 0 := by
          change -u.drift (u.duration-t)-u.reverse.drift t = _
          rw [u.reverse_drift,sub_self]
        change (if VirasoroCollapse.normSq s (w.euler t)=∞ then ∞ else
          ENNReal.ofReal (Real.sqrt ((VirasoroCollapse.normSq s (w.euler t)).toReal +
            (h.reverse.At t-h.reverse.base.drift t)^2))) = _
        simp [EQ]
      exact E.symm.trans J
    rw [R]
    exact wave_round_length hd hn h₀ hs

theorem smooth_short_central_loop (s A ε : ℝ) (h₀ : 0≤s) (hs : s<3/2) (he : 0<ε) :
    ∃ P : CentralPath (SmoothLift.idLift,0) (SmoothLift.idLift,A),
      P.JointSmooth ∧ P.length s < ENNReal.ofReal ε := by
  obtain ⟨n,hn,d,hd,reverse,hA,hL⟩ := central_fiber_collapse s A h₀ hs ε he
  obtain ⟨P,hS,hP⟩ := smooth_standard_loop hd hn h₀ hs
  by_cases H : reverse
  · have HR : A = -centralLoop d n := by
      subst reverse
      simpa [rev_centralLoop] using hA.symm
    let Q := P.reverse.shift (-centralLoop d n)
    have Q₀ : (SmoothLift.idLift,centralLoop d n + -centralLoop d n) = (SmoothLift.idLift,0) := by simp
    have Q₁ : (SmoothLift.idLift,0 + -centralLoop d n) = (SmoothLift.idLift,A) := by simp [HR]
    refine ⟨Q.castEnds Q₀ Q₁,(hS.reverse.shift _).castEnds Q₀ Q₁,?_⟩
    rw [CentralPath.castEnds_length,CentralPath.shift_length,CentralPath.reverse_length,hP]
    subst reverse
    simpa [rev_loopLength] using hL
  · have HR : centralLoop d n = A := by simpa [H] using hA
    have Q₁ : (SmoothLift.idLift,centralLoop d n) = (SmoothLift.idLift,A) := by rw [HR]
    refine ⟨P.castEnds rfl Q₁,hS.castEnds rfl Q₁,?_⟩
    rw [CentralPath.castEnds_length,hP]
    simpa [H] using hL


#print axioms smooth_short_central_loop
