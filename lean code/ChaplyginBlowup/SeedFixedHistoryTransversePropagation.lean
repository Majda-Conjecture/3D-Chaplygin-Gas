import ChaplyginBlowup.SeedTransverseAngularTimeAndValue
import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SeedPreparedFirstAcousticCoefficients

/-! Apply the forced transport estimate, with its true Eulerian time derivative,
on the actual base flow of a fixed history. The same estimate works at any layer. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

set_option maxHeartbeats 14000000 in
theorem PreparedFiniteSeedHistory.transverse_propagation
    {τ₀ speed A Q At Qt B R P r M Mt : ℝ}
    (ht : 0 < τ₀) (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C R₀ Qe Ct Qt' : ℝ, 0 < C ∧ 0 < R₀ ∧ 0 < Qe ∧ 0 < Ct ∧ 0 < Qt' ∧
      ∀ {X τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → ∀ {N : ℕ},
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let Ω := S ×ˢ (univ : Set ℝ)
        ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
          {V : ℕ → SoundProfile} {K : Set Space},
          PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
          let v (z : SpaceTime) := w.v z.1 z.2
          ∀ {κ G : SpaceTime × ℝ → Space} {J : Set Space}, IsCompact J →
            ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ G Ω →
            (∀ t ∈ I, ∀ x ∉ J, ∀ θ, κ ((t,x),θ) = 0 ∧ G ((t,x),θ) = 0) →
            (∀ x θ, κ ((0,x),θ) = 0) →
            (∀ z ∈ S, ∀ θ, fderivWithin ℝ (fun q => κ (q,θ)) S z (1,v z) =
              amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))+G (z,θ)) →
            ∀ j θ, ∀ {D H : ℝ}, 0 ≤ H → R₀ ≤ D →
            let l := List.replicate j ((0,1):SpaceTime × ℝ)
            let U (z : SpaceTime) := orderedDerivativeWithin Ω l κ (z,θ)
            (∀ t : I, SpatialGevreyL2 (fun x => orderedDerivativeWithin Ω l G ((t,x),θ)) (H*μ^2) D) →
            ∀ t : I, let Rv := Qe*(1+12*D)
              SpatialGevreyL2 (fun x => U (t,x)) (C*(H*μ^2*(t:ℝ))) Rv ∧
              SpatialGevreyL2 (fun x => fderivWithin ℝ U S (t,x) (1,0))
                (((Ct*(1+Rv)*(C*τ₀)+1)*H)*μ^2) (max D (Qt'*(1+Rv))) := by
  obtain ⟨V₀,_,_,Rv,hV₀,_,_,hRv,hSlab⟩ := exists_meanSoundSlab_of_preparedGevrey 5 hr hM hMt
  obtain ⟨C,R₀,Qe,Ct,Qt',hC,hR₀,hQe,hCt,hQt,energy⟩ := exists_forcedTransverse_angular_time_and_value
    hV₀ hB (hRv.trans_le (le_max_left Rv R)) hP ht.le
  refine ⟨C,R₀,Qe,Ct,Qt',hC,hR₀,hQe,hCt,hQt,?_⟩
  intro X τ μ hτ hτB hμ N T I S Ω w φ m a P₂ V K data v κ G J hJ hκ hG hOff hInit rate j θ D H hH hRd l U hF t
  have hT : 0 < T := div_pos hτ hμ
  have hSlow : μ*T ≤ τ₀ := by
    change μ*(τ/μ) ≤ τ₀
    rwa [show μ*(τ/μ) = τ by field_simp]
  obtain ⟨_,_,⟨Z,U,Dw,hRead,hSpace,hGev,hDt,_,hTime,hJets⟩,_,_,_,hW,_,hm,_,_,hWoff,_,_,_,_,_,_,_,_,_,hRange,hRay,_⟩ := data
  obtain ⟨_,_,_,_,hVelJets,_,_,_⟩ := hSlab hT hμ Z U Dw hSpace hGev hDt
    (fun l => by
      obtain ⟨F,hF,hFt⟩ := hTime l
      exact ⟨F,hF,fun t => hFt t hT.le⟩) hJets
  have hvZ (t : I) (x : Space) : w.v t x = (Z [] t x).snd := by
    have h := congrArg (fun e : AcousticFibre => e.snd) (hRead t x)
    change w.v t x = (0:Space)+(Z [] t x).snd at h
    simpa only [zero_add] using h
  have hZB (t : I) : SpatialGevreySup (Z [] t : Space → AcousticFibre) (V₀*μ) (max Rv R) :=
    spatialGevreySup_mono (mul_nonneg hV₀.le hμ.le) hRv.le le_rfl (le_max_left _ _) (hVelJets t).1
  have hNB (t : I) : SpatialGevreySup (fun x => m (t,x)) B (max Rv R) :=
    spatialGevreySup_mono hB hR.le le_rfl (le_max_right _ _) (hRay t).1
  have hvOff (t : ℝ) (ht' : t ∈ I) (x : Space) (hx : x ∉ Metric.closedBall (0:Space) (2+T)) :
      w.v t x = 0 := by
    have hh : 2+T < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    exact congrArg Prod.fst (hWoff t ht' x hh)
  exact energy hT hμ.le hSlow hH hRd Z v m κ G hvZ hSpace hZB hW.fst hm hκ hG hNB hRange
    (isCompact_closedBall _ _) hJ hvOff hOff hInit rate j θ hF t

end ChaplyginBlowup.Seed
