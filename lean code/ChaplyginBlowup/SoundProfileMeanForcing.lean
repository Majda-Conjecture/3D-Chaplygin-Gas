import ChaplyginBlowup.SoundProfileMean

/-! Preserve the true forcing in the mean equation at every profile order.
Only the angle-independent part of the fast interaction cancels. -/

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Angle

/-- The source in the manuscript's mean equation for the current order. -/
def profileMeanForce (P : ℝ) (n : ℕ) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) (acoustic : SoundProfile) (z : SpaceTime) : SoundState :=
  -averageOf P (fun θ => profileKnownForce n (m z) V (z,θ)+
    profileFastProduct (m z) (acoustic (z,θ)) (profileAngleDerivative (V 1) (z,θ)))

/-- The source requires only earlier profiles and the given current
longitudinal acoustic part. -/
theorem profileMeanForce_congr {P : ℝ} {n : ℕ} (hn : 2 ≤ n)
    {V W : ℕ → SoundProfile} (h : ∀ j, j < n → V j = W j)
    (m : SpaceTime → Space) (acoustic : SoundProfile) (z : SpaceTime) :
    profileMeanForce P n m V acoustic z = profileMeanForce P n m W acoustic z := by
  unfold profileMeanForce
  have hFirst := h 1 (by omega)
  congr 2
  funext θ
  rw [profileKnownForce_congr h,hFirst]

private theorem profileFastProduct_continuous_of_continuous {m : Space}
    {f g : ℝ → SoundState} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun θ => profileFastProduct m (f θ) (g θ)) := by
  have hEx : Continuous (fun θ => soundExchange m (g θ)) :=
    (hg.snd.smul continuous_const).prodMk ((continuous_const (y := m)).inner (𝕜 := ℝ) hg.fst)
  unfold profileFastProduct
  exact (((continuous_const (y := m)).inner (𝕜 := ℝ) hf.fst).smul hg).sub (hf.snd.smul hEx)

set_option maxHeartbeats 5700000 in
/-- Averaging the complete fast interaction leaves exactly the acoustic
factor in the mean source, together with the genuine earlier-order forcing. -/
theorem profileMeanForce_eq_neg_average_with_mean {P : ℝ} (n : ℕ) (m : SpaceTime → Space)
    {V : ℕ → SoundProfile} {acoustic : SoundProfile} (mean : SoundState) (z : SpaceTime)
    (hFirst : ContDiff ℝ ∞ (V 1))
    (hPer : Function.Periodic (fun θ => V 1 (z,θ)) P)
    (hAcoustic : Continuous (fun θ => acoustic (z,θ)))
    (hKnown : Continuous (fun θ => profileKnownForce n (m z) V (z,θ))) :
    profileMeanForce P n m V acoustic z =
      -averageOf P (fun θ => profileKnownForce n (m z) V (z,θ)+
        profileFastProduct (m z) (mean+acoustic (z,θ)) (profileAngleDerivative (V 1) (z,θ))) := by
  let S (θ : ℝ) := profileKnownForce n (m z) V (z,θ)
  let D (θ : ℝ) := profileAngleDerivative (V 1) (z,θ)
  let A (θ : ℝ) := acoustic (z,θ)
  have hD : Continuous D :=
    (hFirst.continuous_fderiv_apply (by simp)).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hFull := profileFastProduct_continuous_of_continuous (m := m z) ((continuous_const (y := mean)).add hAcoustic) hD
  have hAc := profileFastProduct_continuous_of_continuous (m := m z) hAcoustic hD
  have hAvg := profileFastProduct_average_of_mean_add hFirst z hPer (m z) mean hAcoustic
  change -averageOf P (fun θ => S θ+profileFastProduct (m z) (A θ) (D θ)) =
    -averageOf P (fun θ => S θ+profileFastProduct (m z) (mean+A θ) (D θ))
  have hadd {f g : ℝ → SoundState} (hf : Continuous f) (hg : Continuous g) :
      averageOf P (fun θ => f θ+g θ) = averageOf P f+averageOf P g := by
    unfold averageOf
    rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 P) (hg.intervalIntegrable 0 P),smul_add]
  apply congrArg Neg.neg
  calc
    _ = averageOf P S+averageOf P (fun θ => profileFastProduct (m z) (A θ) (D θ)) := hadd hKnown hAc
    _ = averageOf P S+averageOf P (fun θ => profileFastProduct (m z) (mean+A θ) (D θ)) :=
      congrArg (averageOf P S + ·) hAvg.symm
    _ = _ := (hadd hKnown hFull).symm

end ChaplyginBlowup.Acoustic
