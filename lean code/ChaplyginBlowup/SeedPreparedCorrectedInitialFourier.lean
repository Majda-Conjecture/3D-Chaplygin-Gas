import ChaplyginBlowup.SeedPreparedInitialFourier
import ChaplyginBlowup.SeedPhysicalCorrectionFourier

/-! Apply the finite-profile and Newton Fourier estimates to the very same
physical seed at the initial endpoint of the closed interval. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

theorem PreparedFiniteSeedHistory.corrected_initial_fourier {s : ℝ} (hs : 0 < s)
    (q : ℕ) (hsq : s < q) :
    ∃ C₀ C Cq : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < Cq ∧
      ∀ {X τ μ speed A Q At Qt B R P r M Mt : ℝ}, 2 ≤ X → 0 < τ → 0 < μ →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
        {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      ∀ {freq Bv Bc : ℝ}, 1 ≤ freq → 0 ≤ Bv → 0 ≤ Bc →
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let J (j : ℕ) := Finset.Icc j N
      let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) Angle.period))
      let F (j : ℕ) (y : Space × ℝ) := V j ((0,y.1),y.2)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let U (z : SpaceTime) := W z+∑ j ∈ J 1, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      (∀ j ∈ J 1, ∀ (i : Fin 3) k, k ≤ q+1 →
        eLpNorm (iteratedFDeriv ℝ k (fun y => (F j y).fst i)) 2 ν ≤ ENNReal.ofReal Bv) →
      (∀ j ∈ J 2, ∀ k ≤ q+1, (∀ y, ‖iteratedFDeriv ℝ k (fun y => (F j y).snd) y‖ ≤ Bc) ∧
        eLpNorm (iteratedFDeriv ℝ k (fun y => (F j y).snd)) 2 ν ≤ ENNReal.ofReal Bc) →
      ((J 2).card:ℝ)*Bc*(freq⁻¹)^2 ≤ 1/2 →
      ∀ {α radius : ℝ}, 0 ≤ α → α ≤ (3:ℝ)/2 → 1 ≤ radius →
      ∀ (exactFlow : Flow) (Y : List Space → Trace T (HilbertSpatialL2 AcousticFibre)),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Y l t)) →
      (∀ (t : I), (Y [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight α radius x •
        soundFibreEquiv ((exactFlow.v t x,(exactFlow.ρ t x)⁻¹)-U (t,x))) →
      (∀ x, exactFlow.ρ 0 x = ((U (0,x)).snd)⁻¹) →
      (∀ i : Fin 3, HasNormAtMost s (fun x => exactFlow.v 0 x i)
        (μ*C₀+C*((J 1).card:ℝ)*Bv*freq^(s-1)+Cq*‖spatialSobolevTraceSize Y q‖)) ∧
      HasNormAtMost s (fun x => exactFlow.ρ 0 x-1) (C*((J 2).card:ℝ)*Bc*freq^(s-2)) := by
  obtain ⟨C₀,C,h₀,hC,approx⟩ := PreparedFiniteSeedHistory.initial_fourier hs q hsq
  obtain ⟨Cq,hQ,correct⟩ := correction_velocity_fourier_of_weighted_jets q hsq.le
  refine ⟨C₀,C,Cq,h₀,hC,hQ,?_⟩
  intro X τ μ speed A Q At Qt B R P r M Mt hX hτ hμ N w φ m a P₂ V K data freq Bv Bc hf hv hc
    T I J ν F W U vb cb small α radius hα hα' hrad exactFlow Y weak rep density
  obtain ⟨av,_,aρ⟩ := approx hX hτ hμ data hf hv hc vb cb small
  let ζ (t : I) (x : Space) := soundFibreEquiv ((exactFlow.v t x,(exactFlow.ρ t x)⁻¹)-U (t,x))
  have hT : 0 ≤ T := (div_pos hτ hμ).le
  have bound := correct hT hα hα' hrad Y ζ weak rep
  refine ⟨?_,?_⟩
  · intro i
    let t₀ := leftEndpoint hT
    have err : HasNormAtMost s (fun x => exactFlow.v 0 x i-(U (0,x)).fst i)
        (Cq*‖spatialSobolevTraceSize Y q‖) := by
      have hw := bound i t₀
      change HasNormAtMost s (fun x => (exactFlow.v 0 x-(U (0,x)).fst) i)
        (Cq*‖spatialSobolevTraceSize Y q‖) at hw
      simpa only [PiLp.sub_apply] using hw
    have finite : HasNormAtMost s (fun x => (U (0,x)).fst i) (μ*C₀+C*((J 1).card:ℝ)*Bv*freq^(s-1)) := av i
    have eqv : ((fun x : Space => (U (0,x)).fst i)+(fun x => exactFlow.v 0 x i-(U (0,x)).fst i)) =
        (fun x => exactFlow.v 0 x i) := by
      funext x
      simp only [Pi.add_apply]
      abel
    simpa only [eqv] using finite.add err
  · have q₀ : HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1)
        (C*((J 2).card:ℝ)*Bc*freq^(s-2)) := aρ
    simpa only [density] using q₀

end ChaplyginBlowup.Seed
