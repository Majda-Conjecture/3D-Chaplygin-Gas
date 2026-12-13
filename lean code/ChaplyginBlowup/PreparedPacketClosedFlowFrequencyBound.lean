import ChaplyginBlowup.PreparedPacketFlowFrequency

/-! Convert the time integral of the lift's actual Lipschitz rate into
the frequency-independent distortion bound used by the trial flow. -/

noncomputable section

open scoped NNReal

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_phaseFlow_costs_before_frequency
    {freq T phase : ℝ} (hf : 1 ≤ freq) (hT : 0 ≤ T) (hPhase : 0 ≤ phase)
    (J D C H : ℝ≥0) (tail : ℕ) :
    let k := max 1 phase
    let A := (2+(tail:ℝ))*(k*((D*C:ℝ≥0):ℝ))*T
    let rate := k*(2*freq⁻¹*((D*C:ℝ≥0):ℝ)+(tail:ℝ)*(freq⁻¹)^2*((D*C:ℝ≥0):ℝ))
    let F := max 1 (J*Real.toNNReal (1+(freq*k)*(rate*T)*Real.exp 1))
    let cap := max 1 ((J:ℝ)*(1+(k*A)*Real.exp 1))
    A ≤ freq → rate*T ≤ 1 ∧ (F:ℝ) ≤ cap ∧ T*(H:ℝ)*(F:ℝ)^4 ≤ T*(H:ℝ)*cap^4 := by
  intro k A rate F cap hCut
  have hk : 0 ≤ k := hPhase.trans (le_max_right _ _)
  let B := k*((D*C:ℝ≥0):ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRate : rate = 2*freq⁻¹*B+(tail:ℝ)*(freq⁻¹)^2*B := by dsimp only [rate,B]; ring
  have hA : A = (2*B+(tail:ℝ)*B)*T := by dsimp only [A,B]; ring
  have hJ : 0 ≤ (J:ℝ) := J.coe_nonneg
  have hn := preparedPacket_phaseFlow_frequency_and_distortion hf hT hJ hB hB hk tail
  have hr₀ : 0 ≤ rate := by rw [hRate]; exact hn.1
  have hr : rate*T ≤ 1 := by rw [hRate]; exact hn.2.2.1 (hA ▸ hCut)
  have hF : (F:ℝ) = max 1 ((J:ℝ)*(1+(freq*k)*(rate*T)*Real.exp 1)) := by
    dsimp only [F]
    have hMain : 0 ≤ 1+(freq*k)*(rate*T)*Real.exp 1 := by positivity
    rw [NNReal.coe_max,NNReal.coe_one,NNReal.coe_mul,Real.coe_toNNReal _ hMain]
  have hCap : (F:ℝ) ≤ cap := by rw [hF,hRate]; dsimp only [cap]; rw [hA]; exact hn.2.2.2
  exact ⟨hr,hCap,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ F.coe_nonneg hCap 4) (by positivity)⟩

end ChaplyginBlowup.Acoustic
