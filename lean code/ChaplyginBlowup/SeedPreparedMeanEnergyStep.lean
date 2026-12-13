import ChaplyginBlowup.SeedClosedMeanSourceHierarchy
import ChaplyginBlowup.SeedMeanFibreSourceBounds
import ChaplyginBlowup.SeedPreparedMeanSourceStep
import ChaplyginBlowup.SeedMeanHistoryGevrey
import ChaplyginBlowup.SeedMeanScalarOnPreparedSlab

/-! Apply the slow-time energy bound to the mean of the chosen finite
family, using the differentiated physical source of that very step. -/
noncomputable section
open Set ContinuousLinearMap MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle TimeSobolev

set_option maxHeartbeats 6200000 in
theorem PreparedFiniteSeedHistory.mean_energy_step_with_initial_trace (k : ℕ) (hk : 2 ≤ k)
    {τ₀ r M Mt : ℝ} (ht : 0 < τ₀) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C P Ps : ℝ, ∃ deg : ℕ, 0 < C ∧ 0 < P ∧ 0 < Ps ∧ ∀ {H R : ℝ}, 1 ≤ H → 0 < R →
      let c := ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖+
        ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖
      let g := c*(C*H^3)
      let d := c*meanProfileTimeBudget k 1 H
      ∃ Q C₀ C₁ : ℝ, 0 < Q ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
        Q ≤ P*(1+2*(2*R)) ∧ C₀ ≤ P*g ∧ C₁ ≤ P*(g+d)*(1+2*(2*R)) ∧
        ∃ Cs Rs : ℝ, 0 < Cs ∧ 1 ≤ Rs ∧
        Cs ≤ Ps*(1+C₀+C₁+g+Q+2*(2*R))^deg ∧ Rs ≤ Ps*(1+C₀+C₁+g+Q+2*(2*R))^deg ∧
        ∀ {X τ μ speed A Rv At Rt Bn Rn Pn : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
        ∀ N : ℕ, k < N → ∀ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
        PreparedFiniteSeedHistory X τ μ speed A Rv At Rt Bn Rn Pn r M Mt N w φ m a P₂ V K →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
        let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
        ∃ (ini before : ℕ → SoundProfile) (F L : SpaceTime → SoundState)
          (κ : SpaceTime × ℝ → Space) (U : SoundProfile) (J J' : Set Space),
          ini 1 = (fun e => (profile (angularWidth X) e.2 • a e.1,0)) ∧ ini 2 = P₂ ∧
          (∀ x θ, κ ((0,x),θ) = 0) ∧ FiniteProfileConstruction T period W m ini N V ∧ FiniteProfileConstruction T period W m ini k before ∧
          (∀ j < k, V j = before j) ∧ V k = (fun e => before k e+L e.1+(κ e,0)) ∧
          (∀ x θ, V (k+1) ((0,x),θ) = U ((0,x),θ)) ∧
          IsCompact J ∧ IsCompact J' ∧ ClosedProfileStepEquations T period k W L m before κ U J J' ∧
          ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧ (∀ x, L (0,x) = 0) ∧
          EqOn (soundJetLinearizationWithin S W L) F S ∧
          EqOn F (fun z => -averageOf period (fun β => profileKnownForce k (m z) before (z,β)+
            (⟪m z,(before k (z,β)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,β)).fst,0))) O ∧
          (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (before j) (S ×ˢ (univ : Set ℝ))) ∧
          (∀ t ∈ I, ∀ x ∉ J, F (t,x) = 0 ∧ L (t,x) = 0) ∧
          ((∀ t : I, ∀ θ ∈ Icc 0 period, MeanSourceTimeInputs T μ H R k 1 t m before θ) →
            ∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (F (t,x))) (g*μ^2) (2*(2*R)) ∧
              SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) 1 (t,x)) (d*μ^3) (2*(2*R)) ∧
              SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (C₀*μ) Q ∧
              SpatialGevreyL2 (fun x => fderivWithin ℝ (soundFibreEquiv ∘ L) S (t,x) (1,0)) (C₁*μ^2) Q ∧
              SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (Cs*μ^2) Rs ∧
              SpatialGevreySup (fun x => (L (t,x)).snd) (Cs*μ^2) Rs) := by
  obtain ⟨C,hC,src⟩ := closedMeanSource_spatial_and_time k hk
  obtain ⟨P,hP,energy⟩ := seedSoundMean_existing_Gevrey_polynomial 5 ht.le hr hM hMt
  obtain ⟨Ps,deg,hPs,scalar⟩ := exists_seedMean_scalarGrades_on_preparedSlab_polynomial 5 hr hM hMt
  refine ⟨C,P,Ps,deg,hC,hP,hPs,?_⟩
  intro H R hH hR c g d
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hH₀ := zero_le_one.trans hH
  have hb : 0 ≤ fastProfileTimeBudget 1 H := (profileFastProduct_positive_time 1 (by decide) hH₀).1
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hd : 0 ≤ d := by dsimp only [d,meanProfileTimeBudget]; positivity
  obtain ⟨Q,C₀,C₁,hQ,h₀,h₁,hQR,hC₀,hC₁,sol⟩ := energy (show 0 < 2*(2*R) by positivity) hg hd
  refine ⟨Q,C₀,C₁,hQ,h₀,h₁,hQR,hC₀,hC₁,?_⟩
  let x := 1+C₀+C₁+g+Q+2*(2*R)
  obtain ⟨Cs,Rs,hCs,hRs,hCsx,hRsx,rec⟩ := scalar (x := x) (by dsimp [x]; linarith)
    h₀ h₁ hg hQ.le (show 0 ≤ 2*(2*R) by positivity)
    (by dsimp [x]; linarith) (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  refine ⟨Cs,Rs,hCs,hRs,hCsx,hRsx,?_⟩
  intro X τ μ speed A Rv At Rt Bn Rn Pn hτ hτ₀ hμ hu N hkN w φ m a P₂ V K data T I S O W
  obtain ⟨⟨ini,first,second,hist⟩, _, ⟨Z,Vv,Dv,hRead,hSx,hVv,hDv,hDen,hTime,hJets⟩, _, _, _, hW, _, hm, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, family, _⟩ := data
  obtain ⟨before,F,L,κ,U,J,J',prior,cur,hL,init,kzero,mean,form,hJ,hJ',hF,off,offL,step,early,trace⟩ :=
    hist.completed_step_with_prefix k hk hkN
  have reg (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : ContDiffOn ℝ ∞ (before j) (S ×ˢ (univ : Set ℝ)) := by
    obtain ⟨hj₁,hjk⟩ := Finset.mem_Icc.mp hj
    have vf := (family j (Finset.mem_Icc.mpr ⟨hj₁,hjk.trans hkN.le⟩)).1
    rcases hjk.lt_or_eq with lt | rfl
    · rw [← early j lt]; exact vf
    · have lm : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => L e.1) (S ×ˢ (univ : Set ℝ)) :=
        hL.comp contDiff_fst.contDiffOn (fun _ he => he.1)
      have kt := step.1.prodMk (contDiffOn_const (c := (0:ℝ)))
      apply ((vf.sub kt).sub lm).congr
      intro e _
      change before j e = (V j e-(κ e,0))-L e.1
      rw [cur]
      simp only [add_sub_cancel_right]
  refine ⟨ini,before,F,L,κ,U,J,J',first,second,kzero,hist,prior,early,cur,trace,hJ,hJ',step,hF,hL,init,mean,form,reg,
    fun t ht x hx => ⟨off t ht x hx,offL t ht x hx⟩,?_⟩
  intro lo
  have hT : 0 < T := div_pos hτ hμ
  have slow : μ*T ≤ τ₀ := by
    change μ*(τ/μ) ≤ τ₀
    rw [show μ*(τ/μ) = τ by field_simp]
    exact hτ₀
  have grades := src hH hT period_pos hR.le hμ.le hu 1 m before F J hJ hF off hm reg form lo
  have ff (t : I) := meanFibre_source_and_time hT (show 0 ≤ 2*(2*R) by positivity)
    (show 0 ≤ C*H^3 by positivity) hμ.le hu F t hF (grades t).1 (grades t).2.1
      ((grades t).2.2 1 (by decide) le_rfl).1 ((grades t).2.2 1 (by decide) le_rfl).2
  have htj (l : List (Fin 3)) :
      ∃ B : I → Space →ᵇ AcousticFibre, (∀ t x, B t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
      ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (B t) I t := by
    obtain ⟨B,hB,hBt⟩ := hTime l
    exact ⟨B,hB,fun t => hBt t hT.le⟩
  have ll := sol hT hμ slow W hW Z Vv Dv hRead hSx hVv hDv htj hJets hJ F hF off ff L hL init mean
  have hRange (z : SpaceTime) (hz : z ∈ S) : (W z).snd ∈ Icc ((2:ℝ)⁻¹) 2 := by
    let t : I := ⟨z.1,hz.1⟩
    have h := hDen t z.2
    change (2:ℝ)⁻¹ ≤ (w.ρ t z.2)⁻¹ ∧ (w.ρ t z.2)⁻¹ ≤ 2
    constructor
    · simpa only [one_div] using one_div_le_one_div_of_le ((by norm_num : (0:ℝ) < 1/2).trans_le h.1)
        (h.2.trans (by norm_num : (3:ℝ)/2 ≤ 2))
    · have h' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) h.1
      norm_num [one_div] at h'
      exact h'
  have hσK (t : I) : HasCompactSupport (fun y => (L (t,y)).snd) := by
    have hK : HasCompactSupport (fun y => L (t,y)) := by
      apply hJ.of_isClosed_subset (isClosed_tsupport _)
      exact closure_minimal (fun y hy => by
        by_contra hout
        exact hy (offL t t.property y hout)) hJ.isClosed
    exact hK.comp_left (g := Prod.snd) rfl
  have sc := rec hT hμ hu Z Vv Dv hSx hVv hDv htj hJets W L F hW hL hF hRead hRange mean hσK
    (fun t => ⟨(ll t).1,(ll t).2,(ff t).1⟩)
  exact fun t => ⟨(ff t).1,(ff t).2,(ll t).1,(ll t).2,sc t⟩

set_option maxHeartbeats 6200000 in
theorem PreparedFiniteSeedHistory.mean_energy_step (k : ℕ) (hk : 2 ≤ k)
    {τ₀ r M Mt : ℝ} (ht : 0 < τ₀) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C P Ps : ℝ, ∃ deg : ℕ, 0 < C ∧ 0 < P ∧ 0 < Ps ∧ ∀ {H R : ℝ}, 1 ≤ H → 0 < R →
      let c := ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖+
        ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖
      let g := c*(C*H^3)
      let d := c*meanProfileTimeBudget k 1 H
      ∃ Q C₀ C₁ : ℝ, 0 < Q ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
        Q ≤ P*(1+2*(2*R)) ∧ C₀ ≤ P*g ∧ C₁ ≤ P*(g+d)*(1+2*(2*R)) ∧
        ∃ Cs Rs : ℝ, 0 < Cs ∧ 1 ≤ Rs ∧
        Cs ≤ Ps*(1+C₀+C₁+g+Q+2*(2*R))^deg ∧ Rs ≤ Ps*(1+C₀+C₁+g+Q+2*(2*R))^deg ∧
        ∀ {X τ μ speed A Rv At Rt Bn Rn Pn : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
        ∀ N : ℕ, k < N → ∀ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
        PreparedFiniteSeedHistory X τ μ speed A Rv At Rt Bn Rn Pn r M Mt N w φ m a P₂ V K →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
        let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
        ∃ (ini before : ℕ → SoundProfile) (F L : SpaceTime → SoundState)
          (κ : SpaceTime × ℝ → Space) (U : SoundProfile) (J J' : Set Space),
          FiniteProfileConstruction T period W m ini N V ∧ FiniteProfileConstruction T period W m ini k before ∧
          (∀ j < k, V j = before j) ∧ V k = (fun e => before k e+L e.1+(κ e,0)) ∧
          (∀ x θ, V (k+1) ((0,x),θ) = U ((0,x),θ)) ∧
          IsCompact J ∧ IsCompact J' ∧ ClosedProfileStepEquations T period k W L m before κ U J J' ∧
          ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧ (∀ x, L (0,x) = 0) ∧
          EqOn (soundJetLinearizationWithin S W L) F S ∧
          EqOn F (fun z => -averageOf period (fun β => profileKnownForce k (m z) before (z,β)+
            (⟪m z,(before k (z,β)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,β)).fst,0))) O ∧
          (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (before j) (S ×ˢ (univ : Set ℝ))) ∧
          (∀ t ∈ I, ∀ x ∉ J, F (t,x) = 0 ∧ L (t,x) = 0) ∧
          ((∀ t : I, ∀ θ ∈ Icc 0 period, MeanSourceTimeInputs T μ H R k 1 t m before θ) →
            ∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (F (t,x))) (g*μ^2) (2*(2*R)) ∧
              SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) 1 (t,x)) (d*μ^3) (2*(2*R)) ∧
              SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (C₀*μ) Q ∧
              SpatialGevreyL2 (fun x => fderivWithin ℝ (soundFibreEquiv ∘ L) S (t,x) (1,0)) (C₁*μ^2) Q ∧
              SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (Cs*μ^2) Rs ∧
              SpatialGevreySup (fun x => (L (t,x)).snd) (Cs*μ^2) Rs) := by
  obtain ⟨C,P,Ps,ds,hC,hP,hPs,make⟩ := PreparedFiniteSeedHistory.mean_energy_step_with_initial_trace k hk ht hr hM hMt
  refine ⟨C,P,Ps,ds,hC,hP,hPs,?_⟩
  intro H R hH hR c g d
  obtain ⟨Q,C₀,C₁,hQ,h₀,h₁,qc,c₀,c₁,Cs,Rs,hs,hrs,cs,rs,select⟩ := make hH hR
  refine ⟨Q,C₀,C₁,hQ,h₀,h₁,qc,c₀,c₁,Cs,Rs,hs,hrs,cs,rs,?_⟩
  intro X τ μ speed A Rv At Rt Bn Rn Pn hτ hτ₀ hμ hu N hkN w φ m a P₂ V K data T I S O W
  obtain ⟨ini,before,F,L,κ,U,J,J',_,_,_,rest⟩ := select hτ hτ₀ hμ hu N hkN w φ m a P₂ V K data
  exact ⟨ini,before,F,L,κ,U,J,J',rest⟩

end ChaplyginBlowup.Seed
