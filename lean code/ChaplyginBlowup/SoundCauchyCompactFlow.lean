import ChaplyginBlowup.SoundCauchyClassicalLimit
import ChaplyginBlowup.SoundPhysicalFlow
import ChaplyginBlowup.SoundSpatialSupremum
import ChaplyginBlowup.CompactSmoothL2Jets
import ChaplyginBlowup.CompactFlowSupport
import ChaplyginBlowup.SobolevCompactTrajectory

/-! The same unregularised Cauchy construction applies to the actual
compact exterior data and gives its physical speed bound. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12500000 in
theorem exists_soundCauchyCompactFlow :
    ∃ τ₀ B : ℝ, 0 < τ₀ ∧ 0 < B ∧
      ∀ {T e : ℝ}, 0 < T → 0 < e → e*T ≤ τ₀ → B*e ≤ 1/3 →
      ∀ (v₀ : Space → Space) (c₀ : Space → ℝ) (R₀ : ℝ),
        let f (x : Space) := energyPairMap (c₀ x-1,v₀ x)
        ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0:Space) R₀ →
        (∑ k ∈ range 6, ((5 : ℕ).choose k : ℝ)*∑ J : Fin k → Fin 3,
          ∫ x, ‖orderedDerivative (List.ofFn (fun j => axis (J j))) f x‖^2) ≤ e^2 →
        ∃ w : Flow, SolvesOn w T ∧ w.v 0 = v₀ ∧ w.ρ 0 = (fun x => (c₀ x)⁻¹) ∧
          (∀ t ∈ Icc 0 T, ∀ x, ‖w.v t x‖+‖(w.ρ t x)⁻¹-1‖ ≤ 2*B*e ∧
            1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2) ∧
          (∀ t ∈ Ico 0 T, ∀ x, R₀+t < ‖x‖ → w.v t x = 0 ∧ w.ρ t x = 1) ∧
          ∀ s : ℝ, w.SobolevRegularity s T := by
  obtain ⟨τ₀,rate,hτ,_,hLimit⟩ := exists_soundCauchy_classicalLimit
  obtain ⟨C,hC,hEmbed⟩ := exists_smooth_soundField_bound_of_jets (fun (i : Fin 3) l => i::l)
  let B := 24*C
  have hB : 0 < B := mul_pos (by norm_num) hC
  refine ⟨τ₀,B,hτ,hB,?_⟩
  intro T e hT he hLife hSmall v₀ c₀ R₀ f hf hSupport hSize
  let I := Icc (0:ℝ) T
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  let φ : SpatialTest AcousticFibre := ⟨f,hf,
    (isCompact_closedBall (0:Space) R₀).of_isClosed_subset (isClosed_tsupport f) hSupport,
    fun _ _ => trivial⟩
  have hφ : (φ : Space → AcousticFibre) = f := rfl
  let u (l : List Space) := spatialTestL2 (spatialTestJet φ l)
  have hWeak (l : List Space) (d : Space) : IsSpatialWeakDerivative d (u l) (u (d::l)) :=
    spatialTestJet_hasWeakDerivative φ l d
  have hU : soundCauchySobolevEnergy 5 u ≤ e^2 := by
    unfold soundCauchySobolevEnergy
    simpa only [u,spatialTestJet_norm_sq,hφ,List.ofFn_comp' _ axis,show (5:ℕ)+1 = 6 by rfl] using hSize
  obtain ⟨V,Z,hV₀,hRep,_,hSpace,_,_,hSmooth,hEq,hLow,_,_⟩ :=
    hLimit e T he hT.le hLife u hWeak hU
  have hJet (l : List (Fin 3)) (hl : l.length ≤ 5) (t : I) : ‖V l t‖ ≤ 2*e := by
    refine (norm_soundCoordinateJet_le_sqrtEnergy (fun l => V l t) l hl).trans ?_
    apply (Real.sqrt_le_left (mul_nonneg zero_le_two he.le)).mpr
    simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using hLow t
  have hZ (t : I) (x : Space) : ‖Z [] t x‖ ≤ B*e := by
    have hGrad (l : List (Fin 3)) (i : Fin 3) (y : Space) :
        fderiv ℝ (Z l t : Space → AcousticFibre) y (axis i) = Z (i::l) t y := by
      rw [(hSpace l t y).fderiv,soundSpatialDifferential_axis]
    have h := hEmbed (fun l => (Z l t : Space → AcousticFibre))
      (fun l => soundSpatialJets_contDiff _ (fun j y => hSpace j t y) l)
      hGrad (fun l => V l t) (fun l => hRep l t) [] x
    refine h.trans ?_
    have hTerm (i : Fin 3) : ‖V [] t‖+2*‖V [i] t‖+‖V [i,i] t‖ ≤ 8*e := by
      linarith only [hJet [] (by decide) t,hJet [i] (by simp) t,hJet [i,i] (by simp) t]
    calc
      _ ≤ C*∑ _i : Fin 3,8*e := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hTerm i) hC.le
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,B]; ring
  have hInitial : (Z [] t₀ : Space → AcousticFibre) = f := by
    have h := hRep [] t₀
    rw [hV₀ []] at h
    have hAe : (Z [] t₀ : Space → AcousticFibre) =ᵐ[volume] f :=
      h.symm.trans (spatialTestL2_ae φ)
    exact Measure.eq_of_ae_eq hAe (Z [] t₀).continuous hf.continuous
  obtain ⟨w,hw,hv,hρ,hState,hBd⟩ :=
    exists_classicalSoundFlow_of_closed_trajectory hT hSmall Z (hSmooth []) hEq hZ v₀ c₀ hInitial
  have hOutside : ∀ t ∈ Ico 0 T, ∀ x, R₀+t < ‖x‖ → w.v t x = 0 ∧ w.ρ t x = 1 := by
    apply Gluing.flow_constant_outside_expanding_ball hw
    intro x hx
    have hx' : x ∉ Metric.closedBall (0:Space) R₀ := by
      simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
    have hzero := image_eq_zero_of_notMem_tsupport (f := f) (fun hy => hx' (hSupport hy))
    have hV : v₀ x = 0 := congrArg (fun z : AcousticFibre => z.snd) hzero
    have hC₀ : c₀ x-1 = 0 := congrArg (fun z : AcousticFibre => z.fst) hzero
    rw [hv,hρ]
    refine ⟨hV,?_⟩
    change (c₀ x)⁻¹ = 1
    rw [sub_eq_zero.mp hC₀,inv_one]
  have hSob (s : ℝ) : w.SobolevRegularity s T := by
    apply Sobolev.flow_sobolev_of_common_compact hw (isCompact_closedBall (0:Space) (R₀+T))
    intro t ht x hx
    have hx' : R₀+T < ‖x‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
    exact hOutside t ht x (by linarith only [ht.2,hx'])
  refine ⟨w,hw,hv,hρ,?_,hOutside,hSob⟩
  intro s hs x
  obtain ⟨hV,hR⟩ := hBd s hs x
  have hc : ‖(w.ρ s x)⁻¹-1‖ ≤ B*e := by
    rw [(hState s x).2,add_sub_cancel_left]
    exact (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) _).trans (hZ _ _)
  exact ⟨(add_le_add hV hc).trans_eq (by ring),hR⟩

end ChaplyginBlowup.Acoustic
