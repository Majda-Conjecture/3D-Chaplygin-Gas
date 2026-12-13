import ChaplyginBlowup.SeedPreparedMeanEnergyStep
import ChaplyginBlowup.SeedPreparedMeanHighTime
import ChaplyginBlowup.SeedMeanFibreHigherTime

/-! The same finite history supplies the force, its zero-Cauchy mean
solution, and every prescribed positive time derivative of that solution.
The only profile bounds supplied by the caller are on the incoming layers. -/
noncomputable section
open Set ContinuousLinearMap MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.mean_all_time_step (k b : ℕ) (hk : 2 ≤ k)
    {τ₀ r M Mt speed A Rv At Rt Bn Rn Pn : ℝ} (ht : 0 < τ₀) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C Cf P Ps base Pt : ℝ, ∃ ds dt : ℕ, 0 < C ∧ 0 < Cf ∧ 0 < P ∧ 0 < Ps ∧ 1 ≤ base ∧ 0 < Pt ∧
      ∀ {H R : ℝ}, 1 ≤ H → 0 < R →
      let c := ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖+
        ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖
      let g := c*(C*H^3)
      let d := c*meanProfileTimeBudget k 1 H
      ∃ Q C₀ C₁ Cs Rs D R₁ : ℝ, 0 < Q ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < Cs ∧ 1 ≤ Rs ∧ 0 < D ∧ 0 < R₁ ∧
        Q ≤ P*(1+2*(2*R)) ∧ C₀ ≤ P*g ∧ C₁ ≤ P*(g+d)*(1+2*(2*R)) ∧
        Cs ≤ Ps*(1+C₀+C₁+g+Q+2*(2*R))^ds ∧ Rs ≤ Ps*(1+C₀+C₁+g+Q+2*(2*R))^ds ∧
        let x := base+C₀+C₁+Q+Cf*H^4+2*(2*R)
        D ≤ Pt*x^dt ∧ R₁ ≤ Pt*x^dt ∧
        ∀ {X τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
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
          (∀ x θ, κ ((0,x),θ) = 0) ∧ FiniteProfileConstruction T period W m ini N V ∧
          FiniteProfileConstruction T period W m ini k before ∧
          (∀ i < k, V i = before i) ∧ V k = (fun e => before k e+L e.1+(κ e,0)) ∧
          (∀ y θ, V (k+1) ((0,y),θ) = U ((0,y),θ)) ∧
          IsCompact J ∧ IsCompact J' ∧ ClosedProfileStepEquations T period k W L m before κ U J J' ∧
          ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧ (∀ y, L (0,y) = 0) ∧
          EqOn (soundJetLinearizationWithin S W L) F S ∧
          EqOn F (fun z => -averageOf period (fun β => profileKnownForce k (m z) before (z,β)+
            (⟪m z,(before k (z,β)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,β)).fst,0))) O ∧
          (∀ i ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (before i) (S ×ˢ (univ : Set ℝ))) ∧
          (∀ t ∈ I, ∀ y ∉ J, F (t,y) = 0 ∧ L (t,y) = 0) ∧
          ((∀ t : I, ∀ θ ∈ Icc 0 period, MeanSourceTimeInputs T μ H R k (b+1) t m before θ) →
            ∀ t : I, SpatialGevreyL2 (fun y => soundFibreEquiv (F (t,y))) (g*μ^2) (2*(2*R)) ∧
              SpatialGevreyL2 (fun y => soundFibreEquiv (L (t,y))) (C₀*μ) Q ∧
              SpatialGevreyL2 (gradient (fun y => (L (t,y)).snd)) (Cs*μ^2) Rs ∧
              SpatialGevreySup (fun y => (L (t,y)).snd) (Cs*μ^2) Rs ∧
              ∀ j, 0 < j → j ≤ b+1 → SpatialGevreyL2
                (fun y => soundSlabTimeJet S (soundFibreEquiv ∘ L) j (t,y)) (D*μ^2) R₁) := by
  obtain ⟨C,P,Ps,ds,hC,hP,hPs,energy⟩ := PreparedFiniteSeedHistory.mean_energy_step_with_initial_trace k hk ht hr hM hMt
  obtain ⟨Cf,hCf,source⟩ := meanFibre_uniform_positive_time k b hk
  obtain ⟨base,Pt,dt,hb,hPt,high⟩ := PreparedFiniteSeedHistory.mean_higher_time_grades b
    (speed := speed) (A := A) (Q := Rv) (At := At) (Qt := Rt) (B := Bn) (R := Rn) (P := Pn) hr hM hMt
  refine ⟨C,Cf,P,Ps,base,Pt,ds,dt,hC,hCf,hP,hPs,hb,hPt,?_⟩
  intro H R hH hR c g d
  obtain ⟨Q,C₀,C₁,hQ,h₀,h₁,qc,c₀,c₁,Cs,Rs,hCs,hRs,csc,rsc,make⟩ := energy hH hR
  let x := base+C₀+C₁+Q+Cf*H^4+2*(2*R)
  have fpos : 0 ≤ Cf*H^4 := mul_nonneg hCf.le (by positivity)
  have xb : base ≤ x := by dsimp [x]; linarith
  have x0 : 0 ≤ x := (zero_le_one.trans hb).trans xb
  have cq : Q ≤ x := by dsimp [x]; linarith
  have cz : C₀ ≤ x := by dsimp [x]; linarith
  have ct : C₁ ≤ x := by dsimp [x]; linarith
  have cf : Cf*H^4 ≤ x := by dsimp [x]; linarith
  have cr : 2*(2*R) ≤ x := by dsimp [x]; linarith
  obtain ⟨D,R₁,hD,hR₁,dx,rx,higher⟩ := high x xb
  refine ⟨Q,C₀,C₁,Cs,Rs,D,R₁,hQ,h₀,h₁,hCs,hRs,hD,hR₁,qc,c₀,c₁,csc,rsc,dx,rx,?_⟩
  intro X τ μ hτ hτ₀ hμ hu N hkN w φ m a P₂ V K data T I S O W
  obtain ⟨ini,before,F,L,κ,U,J,J',ini₁,ini₂,κzero,full,prior,prev,cur,trace,hJ,hJ',step,hF,hL,init,eq,form,reg,off,low⟩ :=
    make hτ hτ₀ hμ hu N hkN w φ m a P₂ V K data
  refine ⟨ini,before,F,L,κ,U,J,J',ini₁,ini₂,κzero,full,prior,prev,cur,trace,hJ,hJ',step,hF,hL,init,eq,form,reg,off,?_⟩
  intro inputs
  have basic := low (fun t θ hθ i hi => inputs t θ hθ i (by omega))
  have hm : ContDiffOn ℝ ∞ m S := data.2.2.2.2.2.2.2.2.1
  have hT : 0 < T := div_pos hτ hμ
  have lifted := higher hτ hμ hu data L F hL hF eq (by
    intro t
    have z := (basic t).2.2
    exact ⟨spatialGevreyL2_mono (mul_nonneg h₀ hμ.le) hQ.le (mul_le_mul_of_nonneg_right cz hμ.le) cq z.1,
      spatialGevreyL2_mono (mul_nonneg h₁ (sq_nonneg μ)) hQ.le (mul_le_mul_of_nonneg_right ct (sq_nonneg μ)) cq z.2.1⟩) (by
    intro t j hj hjb
    have s := source hH hT period_pos hR.le hμ.le hu t m before F hF hm reg form
      (fun θ hθ i hi => inputs t θ hθ i (by omega)) j hj hjb
    exact spatialGevreyL2_mono (mul_nonneg fpos (pow_nonneg hμ.le _)) (by positivity)
      (mul_le_mul_of_nonneg_right cf (pow_nonneg hμ.le _)) cr s)
  intro t
  have z := basic t
  exact ⟨z.1,z.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2,fun j hj hjb => lifted j hj hjb t⟩

end ChaplyginBlowup.Seed
