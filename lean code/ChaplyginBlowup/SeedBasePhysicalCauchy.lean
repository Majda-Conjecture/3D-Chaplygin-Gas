import ChaplyginBlowup.SeedBaseCauchyJets
import ChaplyginBlowup.SoundCauchyClassicalLimit
import ChaplyginBlowup.SoundPhysicalFlow
import ChaplyginBlowup.SoundSpatialSupremum
import ChaplyginBlowup.FlowReflection
import ChaplyginBlowup.CompactFlowSupport
import ChaplyginBlowup.SobolevCompactTrajectory

/-! The exact compact prepared data yield a genuine small-amplitude
Chaplygin flow on the original slow-time slab with one lifespan for all
integer Sobolev orders. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 16000000 in
theorem exists_seedBasePhysicalCauchy :
    ∃ (τ₀ μ₀ B : ℝ) (A : ℕ → ℝ), 0 < τ₀ ∧ 0 < μ₀ ∧ 0 < B ∧ (∀ m, 0 < A m) ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (τ μ : ℝ) (hτ : 0 < τ), τ ≤ τ₀ → ∀ hμ : 0 < μ, μ ≤ μ₀ →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        ∃ (w : Flow) (V : List (Fin 3) → C(I,H)) (Z : List (Fin 3) → C(I,Cᵇ)),
          SolvesOn w T ∧ w.v 0 = (μ • seedBaseField X) ∧ w.ρ 0 = (fun _ => 1) ∧
          (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) ∧
          (∀ t ∈ Ico 0 T, ∀ x : Space, 2+t < ‖x‖ → w.v t x = 0 ∧ w.ρ t x = 1) ∧
          (∀ s : ℝ, w.SobolevRegularity s T) ∧
          (∀ t : I, ∀ x, w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst) ∧
          (∀ t : I, ∀ x, ‖w.v t x‖ ≤ B*μ ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2) ∧
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) ∧
          (∀ l t i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
          (∀ l, ∃ D : C(I,H),
            (∀ t : I, (D t : Space → AcousticFibre) =ᵐ[volume]
              fun x => soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (TimeSobolev.traceExtension (div_nonneg hτ.le hμ.le : 0 ≤ T)
              (V l)) (D t) I t) ∧
          (∀ l, ∃ F : I → Cᵇ,
            (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (TimeSobolev.traceExtension (div_nonneg hτ.le hμ.le : 0 ≤ T)
              (Z l)) (F t) I t) ∧
          (∀ m ≥ 5, ∀ t : I, soundCoordinateSobolevEnergy m (fun l => V l t) ≤ μ^2*A m) ∧
          ∃ Y : ℕ → List Space → ℝ → H,
            (∀ n l, Y n l 0 = spatialMollifier n (seedBaseCauchyJet μ X l)) ∧
            (∀ n l e t, IsSpatialWeakDerivative e (Y n l t) (Y n (e::l) t)) ∧
            (∀ n l t, t ∈ I → HasDerivWithinAt (Y n l)
              (spatialMollifierJet n l (soundMollifiedFlux n (Y n [] t))) I t) ∧
            (∀ l (t : I), Tendsto (fun n => Y n (l.map axis) t) atTop (𝓝 (V l t))) ∧
            (∀ l (t : I), Tendsto (fun n => soundBoundedMollifier n (Y n (l.map axis) t)) atTop (𝓝 (Z l t))) ∧
            ∀ l (t : I), Tendsto (fun n => spatialMollifier n (Y n (l.map axis) t)) atTop (𝓝 (V l t)) := by
  choose A hA hEnergy using exists_seedBaseCauchySobolevEnergy_uniform
  obtain ⟨τstar,rate,hτstar,hRate,hLimit⟩ := exists_soundCauchy_classicalLimit
  obtain ⟨C,hC,hSup⟩ := exists_smooth_soundField_bound_of_jets (fun (i : Fin 3) l => i::l)
  let τ₀ := τstar/A 5
  let B := 24*C*A 5
  let μ₀ := 1/(3*B)
  let budget (m : ℕ) := (A m)^2*Real.exp (rate m*A 5*τ₀)
  have hB : 0 < B := mul_pos (mul_pos (by norm_num : (0:ℝ) < 24) hC) (hA 5)
  have hτ₀ : 0 < τ₀ := div_pos hτstar (hA 5)
  have hBudget (m : ℕ) : 0 < budget m :=
    mul_pos (sq_pos_of_pos (hA m)) (Real.exp_pos _)
  refine ⟨τ₀,μ₀,B,budget,hτ₀,by dsimp only [μ₀]; positivity,hB,hBudget,?_⟩
  intro X hX τ μ hτ hτB hμ hμB T I
  have hT : 0 < T := div_pos hτ hμ
  let S := μ*A 5
  let u₀ := seedBaseCauchyJet μ X
  have hS : 0 < S := mul_pos hμ (hA 5)
  have hTime : S*T ≤ τstar := calc
    _ = A 5*τ := by dsimp only [S,T]; field_simp [hμ.ne'] <;> ring
    _ ≤ A 5*τ₀ := mul_le_mul_of_nonneg_left hτB (hA 5).le
    _ = τstar := by
      dsimp only [τ₀]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (hA 5).ne']
  have hSmall : B*μ ≤ 1/3 := by
    have h := (le_div_iff₀ (by positivity : 0 < 3*B)).mp hμB
    linarith only [h,show μ*(3*B) = 3*(B*μ) by ring]
  obtain ⟨V,Z,hV₀,hRep,hWeak,hSpace,hD,hTimeJet,hSmooth,hEq,hLow,hHigh,hApprox⟩ := hLimit S T hS hT.le hTime
    u₀ (seedBaseCauchyJet_weakDerivative μ X) (hEnergy 5 μ X hX)
  have hNorm (l : List (Fin 3)) (hl : l.length ≤ 5) (t : I) : ‖V l t‖ ≤ 2*S := by
    refine (norm_soundCoordinateJet_le_sqrtEnergy (fun l => V l t) l hl).trans ?_
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2*S)).mpr
    simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using hLow t
  have hPoint (t : I) (x : Space) : ‖Z [] t x‖ ≤ B*μ := by
    have hGrad (l : List (Fin 3)) (i : Fin 3) (y : Space) :
        fderiv ℝ (Z l t : Space → AcousticFibre) y (axis i) = Z (i::l) t y := by
      rw [(hSpace l t y).fderiv,soundSpatialDifferential_axis]
    have h := hSup (fun l => (Z l t : Space → AcousticFibre))
      (fun l => soundSpatialJets_contDiff _ (fun j y => hSpace j t y) l)
      hGrad (fun l => V l t) (fun l => hRep l t) [] x
    refine h.trans ?_
    have hTerm (i : Fin 3) : ‖V [] t‖+2*‖V [i] t‖+‖V [i,i] t‖ ≤ 8*S := by
      have h₀ := hNorm [] (by decide) t
      have h₁ := hNorm [i] (by simp) t
      have h₂ := hNorm [i,i] (by simp) t
      linarith only [h₀,h₁,h₂]
    calc
      _ ≤ C*∑ _i : Fin 3,8*S := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hTerm i) hC.le
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,B,S]
        ring
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  have hData : (Z [] t₀ : Space → AcousticFibre) = seedBaseCauchyPerturbation μ X := by
    have h := hRep [] t₀
    rw [hV₀ []] at h
    have hAe : (Z [] t₀ : Space → AcousticFibre) =ᵐ[volume] seedBaseCauchyPerturbation μ X :=
      h.symm.trans (seedBaseCauchyJet_ae μ X [])
    exact Measure.eq_of_ae_eq hAe (Z [] t₀).continuous (seedBaseCauchyPerturbation_contDiff μ X).continuous
  have hInitial : (Z [] t₀ : Space → AcousticFibre) =
      (fun x => energyPairMap ((1:ℝ)-1,(μ • seedBaseField X) x)) := by
    funext x
    rw [congrFun hData x]
    simp only [seedBaseCauchyPerturbation,Pi.smul_apply,sub_self]
  obtain ⟨w,hw,hv₀,hρ₀,hState,hBounds⟩ := exists_classicalSoundFlow_of_closed_trajectory hT
    hSmall Z (hSmooth []) hEq hPoint (μ • seedBaseField X) (fun _ => 1) hInitial
  have hρ₀' : w.ρ 0 = (fun _ => 1) := by simpa only [inv_one] using hρ₀
  have hSym : ∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t) := by
    have hSpeed (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) : ‖w.v t x‖+(w.ρ t x)⁻¹ ≤ B*μ+2 := by
      have h := hBounds t (Ico_subset_Icc_self ht) x
      have hInv : (w.ρ t x)⁻¹ ≤ 2 := by
        calc
          _ ≤ ((1:ℝ)/2)⁻¹ := (inv_le_inv₀ (hw.positiveRho t ht x) (by norm_num)).2 h.2.1
          _ = _ := by norm_num
      exact add_le_add h.1 hInv
    have hOdd : Function.Odd (w.v 0) := by
      rw [hv₀]
      intro x
      simp only [Pi.smul_apply,seedBaseField_odd X x,smul_neg]
    have hEven : Function.Even (w.ρ 0) := by
      rw [hρ₀']
      exact fun _ => rfl
    exact hw.odd_even_of_initial (by positivity) hSpeed hOdd hEven
  have hOutside : ∀ t ∈ Ico 0 T, ∀ x : Space, 2+t < ‖x‖ → w.v t x = 0 ∧ w.ρ t x = 1 := by
    apply Gluing.flow_constant_outside_expanding_ball hw
    intro x hx
    have hx' : x ∉ Metric.closedBall (0:Space) 2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
    have hZero := image_eq_zero_of_notMem_tsupport
      (f := seedBaseField X) (fun h => hx' (seedBaseField_commonSupport X h))
    simp only [hv₀,hρ₀',Pi.smul_apply,hZero,smul_zero,and_self]
  have hSob (s : ℝ) : w.SobolevRegularity s T := by
    apply Sobolev.flow_sobolev_of_common_compact hw (isCompact_closedBall (0:Space) (2+T))
    intro t ht x hx
    have hx' : 2+T < ‖x‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
    exact hOutside t ht x (by linarith only [ht.2,hx'])
  refine ⟨w,V,Z,hw,hv₀,hρ₀',hSym,hOutside,hSob,?_,
    fun t x => hBounds t t.property x,hRep,hWeak,hSpace,hD,hTimeJet,?_,hApprox⟩
  · intro t x
    simpa only [projIcc_of_mem hT.le t.property] using hState t x
  · intro m hm t
    have hSlow : μ*(t:ℝ) ≤ τ₀ := calc
      _ ≤ μ*T := mul_le_mul_of_nonneg_left t.property.2 hμ.le
      _ = τ := by
        dsimp only [T]
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hμ.ne']
      _ ≤ _ := hτB
    have hExp : rate m*S*(t:ℝ) ≤ rate m*A 5*τ₀ := by
      rw [show rate m*S*(t:ℝ) = (rate m*A 5)*(μ*(t:ℝ)) by dsimp only [S]; ring]
      exact mul_le_mul_of_nonneg_left hSlow (mul_nonneg (hRate m).le (hA 5).le)
    refine (hHigh m hm t).trans ?_
    exact (mul_le_mul (hEnergy m μ X hX) (Real.exp_le_exp.mpr hExp)
      (Real.exp_pos _).le (sq_nonneg _)).trans_eq (by dsimp only [budget]; ring)

end ChaplyginBlowup.Seed
