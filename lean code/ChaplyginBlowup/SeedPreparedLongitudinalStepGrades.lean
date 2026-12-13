import ChaplyginBlowup.SeedPreparedLongitudinalMultiplier
import ChaplyginBlowup.SeedLongitudinalPrimitiveComponentGrades
import ChaplyginBlowup.SeedFiniteProfileInitialTrace

/-! Each incoming longitudinal profile in one prepared finite seed has
the physical component bounds read from its own remainder. The coefficient
of the inverse is estimated directly from this seed. At time zero the
result is the corresponding coefficient of the final finite history. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.longitudinal_step_spatial_grades
    {speed A Q At Qt B Rm P r M Mt : ℝ} (hB : 0 ≤ B) (hRm : 0 < Rm)
    (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → ∀ N k : ℕ, 2 ≤ k → k < N →
      ∀ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rm P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      ∃ (ini before : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (U F : SoundProfile) (J J' : Set Space),
        ini 1 = (fun e => (profile (angularWidth X) e.2 • a e.1,0)) ∧ ini 2 = P₂ ∧
        FiniteProfileConstruction T period W m ini N V ∧ FiniteProfileConstruction T period W m ini k before ∧
        IsCompact J ∧ IsCompact J' ∧ ClosedProfileStepEquations T period k W L m before κ U J J' ∧
        (∀ s ∈ Icc (0:ℝ) T, ∀ x ∉ J', ∀ β, F ((s,x),β) = 0) ∧
        (∀ x θ, V (k+1) ((0,x),θ) = U ((0,x),θ)) ∧ ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)) ∧
        (∀ z ∈ S, Function.Periodic (fun β => F (z,β)) period ∧ averageOf period (fun β => F (z,β)) = 0) ∧
        (∀ z ∈ S, ∀ β, U (z,β) = -phaseAcousticInverse (W z).snd (m z) (normalizedPrimitive period (fun s => F (z,s)) β)) ∧
        (∀ e ∈ O ×ˢ (univ : Set ℝ), F e = profileLinearized W (fun q => before k q+L q.1+(κ q,0)) e+
          profileKnownForce k (m e.1) before e+(⟪m e.1,(L e.1+before k e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)) ∧
        ∀ t : Icc (0:ℝ) T, ∀ {H R : ℝ}, 0 ≤ H → 0 ≤ R →
          (∀ θ, SpatialGevreyL2 (fun x => (F ((t,x),θ)).fst) (H*μ^2) R ∧
            SpatialGevreyL2 (fun x => (F ((t,x),θ)).snd) (H*μ) R) →
          ∀ θ, SpatialGevreyL2 (fun x => (U ((t,x),θ)).fst) (C*H*μ) (2*max R₀ R) ∧
            SpatialGevreyL2 (fun x => (U ((t,x),θ)).snd) (C*H*μ^2) (2*max R₀ R) := by
  obtain ⟨D,R₀,hD,hR₀,mult⟩ := PreparedFiniteSeedHistory.longitudinal_multiplier
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hRm hP hr hM hMt
  let Ls := (lsmul ℝ ℝ (E := Space)).flip
  let Li := innerSL ℝ (E := Space)
  let C := 1+(‖Ls‖+‖Li‖)*D*(2*period)
  have hp := period_pos
  refine ⟨C,R₀,by dsimp only [C]; positivity,hR₀,?_⟩
  intro X τ μ hτ hμ hμ₁ N k hk hkN w φ m a P₂ V K data T S O W
  obtain ⟨hcoef,gcoef⟩ := mult hτ hμ hμ₁ N w φ m a P₂ V K data
  obtain ⟨⟨ini,ini₁,ini₂,hist⟩,_⟩ := data
  obtain ⟨before,L,κ,U,J,J',prev,hJ,hJ',step,trace⟩ := hist.initial_longitudinal_step k hk hkN
  obtain ⟨F,hF,off,per,read,src,grad⟩ := step.longitudinal_spatial_grades hp hJ'
  refine ⟨ini,before,L,κ,U,F,J,J',ini₁,ini₂,hist,prev,hJ,hJ',step,off,trace,hF,per,(fun z hz β => read (z,β) ⟨hz,mem_univ β⟩),src,?_⟩
  intro t H R hH hR g θ
  have hmax : 0 < max R₀ R := hR₀.trans_le (le_max_left _ _)
  have v := grad t θ (mul_nonneg hH (sq_nonneg μ)) hD.le (mul_nonneg hH hμ.le) hmax.le
    (contDiffOn_univ.mp (hcoef.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩)))
    (spatialGevreySup_mono hD.le hR₀.le le_rfl (le_max_left _ _) (gcoef t).1)
    (fun β => ⟨spatialGevreyL2_mono (by positivity) hR le_rfl (le_max_right _ _) (g β).1,
      spatialGevreyL2_mono (by positivity) hR le_rfl (le_max_right _ _) (g β).2⟩)
  have cap (K : ℝ) (hK : K ≤ ‖Ls‖+‖Li‖) (ε : ℝ) (he : 0 ≤ ε) :
      K*D*(2*period*(H*ε)) ≤ C*H*ε := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hD.le) (by positivity : 0 ≤ 2*period)
    have h' : K*D*(2*period) ≤ C := h.trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ = K*D*(2*period)*H*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hH) he
  exact ⟨spatialGevreyL2_mono (by positivity) (by positivity) (cap _ (le_add_of_nonneg_right (norm_nonneg Li)) μ hμ.le) le_rfl v.1,
    spatialGevreyL2_mono (by positivity) (by positivity) (cap _ (le_add_of_nonneg_left (norm_nonneg Ls)) _ (sq_nonneg μ)) le_rfl v.2⟩

end ChaplyginBlowup.Seed
