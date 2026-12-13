import ChaplyginBlowup.SeedMeanTimeSourceInputs
import ChaplyginBlowup.SeedGevreySpatialSupProducts

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

theorem MeanSourceTimeInputs.mono {T μ H R H' R' : ℝ} {k n n' : ℕ}
    {t : Icc (0:ℝ) T} {m : SpaceTime → Space} {V : ℕ → SoundProfile} {θ : ℝ}
    (g : MeanSourceTimeInputs T μ H R k n t m V θ) (hμ : 0 ≤ μ) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hh : H ≤ H') (rr : R ≤ R') (hn : n' ≤ n) :
    MeanSourceTimeInputs T μ H' R' k n' t m V θ := by
  have sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E} {e : ℕ}
      (hf : SpatialGevreySup f (H*μ^e) R) : SpatialGevreySup f (H'*μ^e) R' :=
    spatialGevreySup_mono (mul_nonneg hH (pow_nonneg hμ _)) hR
      (mul_le_mul_of_nonneg_right hh (pow_nonneg hμ _)) rr hf
  have l2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E} {e : ℕ}
      (hf : SpatialGevreyL2 f (H*μ^e) R) : SpatialGevreyL2 f (H'*μ^e) R' :=
    spatialGevreyL2_mono (mul_nonneg hH (pow_nonneg hμ _)) hR
      (mul_le_mul_of_nonneg_right hh (pow_nonneg hμ _)) rr hf
  intro i hi
  obtain ⟨normals,early,now,angle⟩ := g i (hi.trans hn)
  refine ⟨sup normals,?_,sup now,l2 angle⟩
  intro j hj low
  obtain ⟨v,c,grad,angular⟩ := early j hj low
  exact ⟨sup v,sup c,fun a => ⟨l2 (grad a).1,l2 (grad a).2⟩,
    fun h => ⟨l2 (angular h).1,l2 (angular h).2⟩⟩

end ChaplyginBlowup.Seed
