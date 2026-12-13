import ChaplyginBlowup.SoundWeightedRateTame

/-! Substitute the same first-rate estimate into the two second-rate
products. High background norms still occur only linearly. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 18000000 in
theorem soundWeightedTimeRates_tame_combine
    {K A B B₁ U₀ U F₀ F F₁ V₀ V W : ℝ}
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁)
    (hU₀ : 0 ≤ U₀) (hU : 0 ≤ U) (hF₀ : 0 ≤ F₀) (hF : 0 ≤ F) (hF₁ : 0 ≤ F₁)
    (hV₀ : V₀ ≤ K*(F₀+(1+2*A)*U₀))
    (hV : V ≤ K*(F+(1+A)*U+B*U₀))
    (hW : W ≤ K*(F₁+(1+A)*V+B*V₀+(1+A)*U+B₁*U₀)) :
    max V W ≤ 6*K^2*(1+A)^2*(F+F₁+U+(B+B₁)*(F₀+U₀)) := by
  let Q := 1+A
  let S := F₀+U₀
  let L := F+F₁+U+(B+B₁)*S
  have hQ : 1 ≤ Q := by dsimp only [Q]; linarith
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hS : 0 ≤ S := add_nonneg hF₀ hU₀
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hBLS : B*S ≤ L := by
    dsimp only [L]
    nlinarith only [hF,hF₁,hU,mul_nonneg hB₁ hS]
  have hB₁LS : B₁*S ≤ L := by
    dsimp only [L]
    nlinarith only [hF,hF₁,hU,mul_nonneg hB hS]
  have hUlow : U₀ ≤ S := by dsimp only [S]; linarith
  have hV₀' : V₀ ≤ 2*K*Q*S := by
    have hSmall : F₀+(1+2*A)*U₀ ≤ 2*Q*S := by
      dsimp only [Q,S]
      nlinarith only [hA,hF₀,hU₀,mul_nonneg hA hF₀]
    exact hV₀.trans ((mul_le_mul_of_nonneg_left hSmall hK₀).trans_eq (by ring))
  have hV' : V ≤ K*Q*L := by
    have hFirst : F+Q*U+B*U₀ ≤ F+Q*U+(B+B₁)*S := by
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_left hUlow hB).trans (mul_le_mul_of_nonneg_right (by linarith) hS)
    have hSecond : F+Q*U+(B+B₁)*S ≤ Q*L := by
      calc
        _ ≤ Q*F+Q*U+Q*((B+B₁)*S) := by
          exact add_le_add (add_le_add
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hF) le_rfl)
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ (B+B₁)*S))
        _ ≤ _ := by
          dsimp only [L]
          nlinarith only [mul_nonneg hQ₀ hF₁]
    exact hV.trans ((mul_le_mul_of_nonneg_left (hFirst.trans hSecond) hK₀).trans_eq (by ring))
  have hF₁L : F₁ ≤ L := by
    dsimp only [L]
    nlinarith only [hF,hU,mul_nonneg (add_nonneg hB hB₁) hS]
  have hUL : U ≤ L := by
    dsimp only [L]
    nlinarith only [hF,hF₁,mul_nonneg (add_nonneg hB hB₁) hS]
  have hB₁L : B₁*U₀ ≤ L := (mul_le_mul_of_nonneg_left hUlow hB₁).trans hB₁LS
  have hW' : W ≤ K*(L+K*Q^2*L+2*K*Q*L+Q*L+L) := by
    refine hW.trans (mul_le_mul_of_nonneg_left ?_ hK₀)
    have hT₁ : Q*V ≤ K*Q^2*L := (mul_le_mul_of_nonneg_left hV' hQ₀).trans_eq (by ring)
    have hT₂ : B*V₀ ≤ 2*K*Q*L := calc
      _ ≤ B*(2*K*Q*S) := mul_le_mul_of_nonneg_left hV₀' hB
      _ = 2*K*Q*(B*S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBLS (by positivity)
    exact add_le_add (add_le_add (add_le_add (add_le_add hF₁L hT₁) hT₂)
      (mul_le_mul_of_nonneg_left hUL hQ₀)) hB₁L
  have hQsq : Q ≤ Q^2 := by
    calc
      Q = Q*1 := (mul_one _).symm
      _ ≤ Q*Q := mul_le_mul_of_nonneg_left hQ hQ₀
      _ = _ := (pow_two _).symm
  have hKQ : 1 ≤ K*Q^2 := by
    have hQ₂ : 1 ≤ Q^2 := hQ.trans hQsq
    simpa only [one_mul] using mul_le_mul hK hQ₂ zero_le_one hK₀
  have hL₁ : L ≤ K*Q^2*L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hKQ hL
  have hL₂ : Q*L ≤ K*Q^2*L := by
    apply mul_le_mul_of_nonneg_right _ hL
    exact hQsq.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (sq_nonneg Q))
  have hL₃ : 2*K*Q*L ≤ 2*(K*Q^2*L) := by
    rw [show 2*(K*Q^2*L) = 2*K*Q^2*L by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQsq (by positivity)) hL
  have hSum : L+K*Q^2*L+2*K*Q*L+Q*L+L ≤ 6*(K*Q^2*L) := by
    linarith only [hL₁,hL₂,hL₃]
  apply max_le
  · refine hV'.trans ?_
    rw [show 6*K^2*(1+A)^2*(F+F₁+U+(B+B₁)*(F₀+U₀)) = K*(6*(K*Q^2*L)) by
      dsimp only [Q,L,S]; ring]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hL₂.trans ?_) hK₀
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · exact hW'.trans ((mul_le_mul_of_nonneg_left hSum hK₀).trans_eq (by dsimp only [Q,L,S]; ring))

end ChaplyginBlowup.Acoustic
