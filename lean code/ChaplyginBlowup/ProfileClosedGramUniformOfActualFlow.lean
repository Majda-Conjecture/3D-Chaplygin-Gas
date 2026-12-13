import ChaplyginBlowup.ProfileGramCoefficientsOfActualFlow
import ChaplyginBlowup.ProfileUniformLabelAngleCoefficients
import ChaplyginBlowup.ClosedSlabTraceCurrying

/-! The coefficients in the closed transverse recursion have a common
finite time-grade budget obtained from the actual flow. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight TimeSobolev Variational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem orderedTimeSlice_congr_closedLabels {T : ℝ} {O : Set Space}
    (hO : IsOpen O) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : ℝ × (Space × ℝ) → F}
    (h : EqOn U V (Icc (0:ℝ) T ×ˢ (O ×ˢ (univ : Set ℝ))))
    (t : Icc (0:ℝ) T) (j m : ℕ) {x : Space × ℝ} (hx : x.1 ∈ O) :
    orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T U j t) x m =
      orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T V j t) x m := by
  apply PiLp.ext
  intro w
  apply orderedDerivative_congr (hO.prod isOpen_univ)
  · intro y hy
    exact iteratedDerivWithin_congr (fun _ hs => h ⟨hs,hy⟩) t.property
  · exact ⟨hx,mem_univ _⟩

set_option maxHeartbeats 18000000 in
theorem exists_closedGram_uniformLabelAngle_of_actualFlow :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T a r H L θ : ℝ} (hT : 0 < T) {O : Set Space} (_ : IsOpen O)
      (X Y v : SpaceTime → Space) (R : E →ₗᵢ[ℝ] Space) (N : ℕ)
      (Q Q₁ : Space → Trace T (E →L[ℝ] Space)),
      0 ≤ a → 1 ≤ r → 0 ≤ H → 0 ≤ L → 0 < θ → θ ≤ 1 →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let D := I ×ˢ (O ×ˢ (univ : Set ℝ))
      let F := velocityJacobian X
      let G := velocityJacobian Y ∘ flowLift X
      let V := v ∘ flowLift X
      let K (k : ℕ) := H*profileTimeFactor L k
      let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
      let Q₁f (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q₁ z.2.1) z.1
      let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
      let B (z : ℝ × (Space × ℝ)) := -(2:ℝ) • (P z).comp (Q₁f z)
      let Aflow (z : ℝ × (Space × ℝ)) : Space × ℝ := (G (z.1,z.2.1) (V (z.1,z.2.1)),0)
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) x, HasDerivWithinAt (fun u => X (u,x)) (v (t,X (t,x))) I (t:ℝ)) →
      (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      ProfileTotalJetBound T F N 0 a r K → ProfileTotalJetBound T G N 0 a r K → ProfileTotalJetBound T V N 0 a r K →
      (∀ y ∈ O, ∀ t : I, Q y t = (F (t,y)).comp R.toContinuousLinearMap) →
      (∀ y ∈ O, ∀ t : I, Q₁ y t = (velocityJacobian v (flowLift X (t,y))).comp (Q y t)) →
      let Hq := ‖R.toContinuousLinearMap‖*H
      let Kf := 1+H
      let radius := 2*r*(1+3*Kf^2*Hq^2)
      let Ci := 2*Kf^2
      let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
      let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
      let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
      let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
      let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
      let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
      let A := a+θ*(1+a)
      let ρ := 2*max r radius
      let cost (C : ℕ → ℝ) (shift : ℕ) := ∑ j ∈ range (N+1),
        C j*ρ^(j+shift)*Real.exp (Cs*(1+a)*(1+(↑(j+shift):ℝ))^16*(θ⁻¹)^15)
      let Cq := cost (fun k => Hq*profileTimeFactor L k) 0
      let Cq₁ := cost (fun k => Hq*profileTimeFactor L k) 1
      let Cp := cost Pcap 0
      let Cb := cost Bcap 1
      let Cv := cost Acap 0
      ContDiffOn ℝ ∞ Qf D ∧ ContDiffOn ℝ ∞ Q₁f D ∧ ContDiffOn ℝ ∞ P D ∧
      (∀ y ∈ O, ‖Q y‖ ≤ Hq ∧ ‖Q₁ y‖ ≤ Hq*weight 1 a r) ∧
      (∀ y ∈ O, ∀ (t : I) u, ‖u‖ ≤ Kf*‖Q y t u‖) ∧
      0 ≤ Cq ∧ 0 ≤ Cq₁ ∧ 0 ≤ Cp ∧ 0 ≤ Cb ∧ 0 ≤ Cv ∧
      ∀ (t : I) j, j ≤ N → ∀ (x : Space × ℝ), x.1 ∈ O → ∀ m,
        let jet := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℝ × (Space × ℝ) → F) =>
          ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T u j t) x m‖
        jet Qf ≤ Cq*weight m A ρ ∧ jet Q₁f ≤ Cq₁*weight m A ρ ∧ jet P ≤ Cp*weight m A ρ ∧
          jet B ≤ Cb*weight m A ρ ∧ jet Aflow ≤ Cv*weight m A ρ := by
  obtain ⟨Ca,hCa,hShift⟩ := lemma_3_4
  refine ⟨Ca,hCa,?_⟩
  intro T a r H L θ hT O hO X Y v R N Q Q₁ ha hr hH hL hθ hθ₁
    I S D F G V K Qf Q₁f P B Aflow hX hY hv hPath hYX hXY hFb hGb hVb hQvalue hQ₁value
    Hq Kf radius Ci Lp Qcap Icap Pcap Bcap Acap A ρ cost Cq Cq₁ Cp Cb Cv
  let q (z : SpaceTime) := (F z).comp R.toContinuousLinearMap
  let q₁ (z : SpaceTime) := (velocityJacobian v (flowLift X z)).comp (q z)
  let pp (z : SpaceTime) := (Ring.inverse (gramOperator (q z))).comp (q z).adjoint
  let bb (z : SpaceTime) := -(2:ℝ) • (pp z).comp (q₁ z)
  let aa (z : SpaceTime) : Space × ℝ := (G z (V z),0)
  obtain ⟨hq,hq₁,hp,hb,hv',_,hFiber,hqBound,hq₁Bound,hpBound,hbBound,hvBound⟩ :=
    profile_gramCoefficients_totalJetBound_of_actualFlow hT X Y v R N ha (zero_lt_one.trans_le hr) hH hL
      hX hY hv hPath hYX hXY hFb hGb hVb
  let label (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  have hLabel : ContDiff ℝ ∞ label := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hMap : MapsTo label D S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hEqQ : EqOn Qf (q ∘ label) D := fun z hz => by
    change Q z.2.1 (projIcc 0 T hT.le z.1) = (F (z.1,z.2.1)).comp R.toContinuousLinearMap
    rw [projIcc_of_mem hT.le hz.1]
    exact hQvalue z.2.1 hz.2.1 ⟨z.1,hz.1⟩
  have hEqQ₁ : EqOn Q₁f (q₁ ∘ label) D := fun z hz => by
    have h := hQ₁value z.2.1 hz.2.1 ⟨z.1,hz.1⟩
    rw [hQvalue z.2.1 hz.2.1 ⟨z.1,hz.1⟩] at h
    change Q₁ z.2.1 (projIcc 0 T hT.le z.1) = (velocityJacobian v (flowLift X (z.1,z.2.1))).comp (q (z.1,z.2.1))
    rw [projIcc_of_mem hT.le hz.1]
    exact h
  have hEqP : EqOn P (pp ∘ label) D := fun z hz => by
    dsimp only [P,pp,Function.comp_apply]
    rw [hEqQ hz]
    rfl
  have hEqB : EqOn B (bb ∘ label) D := fun z hz => by
    dsimp only [B,bb,Function.comp_apply]
    rw [hEqP hz,hEqQ₁ hz]
    rfl
  have hQL : ContDiffOn ℝ ∞ (q ∘ label) D := hq.comp hLabel.contDiffOn hMap
  have hQ₁L : ContDiffOn ℝ ∞ (q₁ ∘ label) D := hq₁.comp hLabel.contDiffOn hMap
  have hPL : ContDiffOn ℝ ∞ (pp ∘ label) D := hp.comp hLabel.contDiffOn hMap
  have hHq : 0 ≤ Hq := mul_nonneg (norm_nonneg _) hH
  have hCi : 0 ≤ Ci := by dsimp only [Ci]; positivity
  have hLp : 0 ≤ Lp := hL.trans (le_max_left _ _)
  have hradius : 0 ≤ radius := by dsimp only [radius]; positivity
  have hRmax : 1 ≤ max r radius := hr.trans (le_max_left _ _)
  have hρ : 1 ≤ ρ := by dsimp only [ρ]; linarith only [hRmax]
  have hqPos (k : ℕ) : 0 ≤ Hq*profileTimeFactor L k := mul_nonneg hHq (profileTimeFactor_nonneg hL k)
  have hLow (y : Space) (hy : y ∈ O) : ‖Q y‖ ≤ Hq ∧ ‖Q₁ y‖ ≤ Hq*weight 1 a r := by
    constructor
    · apply (ContinuousMap.norm_le _ hHq).mpr
      intro t
      rw [hQvalue y hy t]
      simpa [profileSlabTimeSlice,profileTimeFactor,weight] using hqBound t 0 (Nat.zero_le N) y 0
    · have hw : 0 ≤ weight 1 a r := by unfold weight; positivity
      apply (ContinuousMap.norm_le _ (mul_nonneg hHq hw)).mpr
      intro t
      rw [hQ₁value y hy t,hQvalue y hy t]
      simpa [profileSlabTimeSlice,profileTimeFactor] using hq₁Bound t 0 (Nat.zero_le N) y 0
  have hLiftFiber (y : Space) (hy : y ∈ O) (t : I) (u : E) : ‖u‖ ≤ Kf*‖Q y t u‖ := by
    rw [hQvalue y hy t]
    exact hFiber (t,y) ⟨t.property,mem_univ _⟩ u
  have hqcap (k : ℕ) : 0 ≤ Qcap k := mul_nonneg hHq (profileTimeFactor_nonneg hLp k)
  have hicap (k : ℕ) : 0 ≤ Icap k := mul_nonneg hCi (profileTimeFactor_nonneg hLp k)
  have hpcap (k : ℕ) : 0 ≤ Pcap k := sum_nonneg fun j _ => by have := hicap j; have := hqcap (k-j); positivity
  have hbcap (k : ℕ) : 0 ≤ Bcap k := mul_nonneg (by norm_num)
    (sum_nonneg fun j _ => by have := hpcap j; have := hqcap (k-j); positivity)
  have hacap (k : ℕ) : 0 ≤ Acap k := by dsimp only [Acap]; have := profileTimeFactor_nonneg hL k; positivity
  have hCost (M : ℕ → ℝ) (p : ℕ) (hM : ∀ j, 0 ≤ M j) : 0 ≤ cost M p :=
    sum_nonneg fun j _ => by have := hM j; dsimp only [ρ]; positivity
  have hBudget {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (u : SpaceTime → F) (shift : ℕ) (M : ℕ → ℝ)
      (hu : ContDiffOn ℝ ∞ u S) (hM : ∀ j, 0 ≤ M j)
      (hJet : ProfileTotalJetBound T u N shift a (max r radius) M) :
      ∀ (t : I) j, j ≤ N → ∀ (x : Space × ℝ) m,
        ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (u ∘ label) j t) x m‖ ≤
          cost M shift*weight m A ρ := by
    intro t j hj x m
    have hJ := hJet.labelAngleLift hT (zero_le_one.trans hRmax) hM hu t j hj x m
    have hShifted := (hShift m (j+shift) a 0 ρ θ ha le_rfl hρ hθ hθ₁).1
    rw [zero_mul,Real.exp_zero,one_mul,add_zero,← Nat.add_assoc] at hShifted
    have hc : M j*ρ^(j+shift)*Real.exp (Ca*(1+a)*(1+(↑(j+shift):ℝ))^16*(θ⁻¹)^15) ≤ cost M shift := by
      unfold cost
      exact single_le_sum (f := fun i : ℕ => M i*ρ^(i+shift)*Real.exp (Ca*(1+a)*(1+(↑(i+shift):ℝ))^16*(θ⁻¹)^15))
        (fun i _ => by have := hM i; positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
    refine hJ.trans ((mul_le_mul_of_nonneg_left hShifted (hM j)).trans ?_)
    calc
      _ = (M j*ρ^(j+shift)*Real.exp (Ca*(1+a)*(1+(↑(j+shift):ℝ))^16*(θ⁻¹)^15))*weight m A ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by unfold weight; positivity)
  refine ⟨hQL.congr hEqQ,hQ₁L.congr hEqQ₁,hPL.congr hEqP,hLow,hLiftFiber,hCost _ _ hqPos,hCost _ _ hqPos,
    hCost _ _ hpcap,hCost _ _ hbcap,hCost _ _ hacap,?_⟩
  intro t j hj x hx m jet
  rw [show jet Qf = jet (q ∘ label) from congrArg norm (orderedTimeSlice_congr_closedLabels hO hEqQ t j m hx),
    show jet Q₁f = jet (q₁ ∘ label) from congrArg norm (orderedTimeSlice_congr_closedLabels hO hEqQ₁ t j m hx),
    show jet P = jet (pp ∘ label) from congrArg norm (orderedTimeSlice_congr_closedLabels hO hEqP t j m hx),
    show jet B = jet (bb ∘ label) from congrArg norm (orderedTimeSlice_congr_closedLabels hO hEqB t j m hx)]
  exact ⟨hBudget q 0 _ hq hqPos (hqBound.mono_radius (zero_le_one.trans hr) (le_max_left _ _) (fun k _ => hqPos k)) t j hj x m,
    hBudget q₁ 1 _ hq₁ hqPos (hq₁Bound.mono_radius (zero_le_one.trans hr) (le_max_left _ _) (fun k _ => hqPos k)) t j hj x m,
    hBudget pp 0 _ hp hpcap (hpBound.mono_radius hradius (le_max_right _ _) (fun k _ => hpcap k)) t j hj x m,
    hBudget bb 1 _ hb hbcap (hbBound.mono_radius hradius (le_max_right _ _) (fun k _ => hbcap k)) t j hj x m,
    hBudget aa 0 _ hv' hacap (hvBound.mono_radius (zero_le_one.trans hr) (le_max_left _ _) (fun k _ => hacap k)) t j hj x m⟩

end ChaplyginBlowup.Ray
