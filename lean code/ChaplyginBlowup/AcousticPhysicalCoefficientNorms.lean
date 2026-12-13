import ChaplyginBlowup.AcousticFeedbackPerturbation
import ChaplyginBlowup.AcousticVelocityCoefficientNorms
import ChaplyginBlowup.PositiveCoefficientPowers

/-! The decaying parts of the three actual acoustic multipliers are
controlled by the physical Sobolev norms of the background. The factor
from the fixed spatial weight is kept separate from these norms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Sobolev

theorem orderedCoordinate_norm_le_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (I : List (Fin 3))
    (hMem : MemLp (iteratedFDeriv ℝ I.length f) 2 (volume : Measure Space)) :
    let A := orderedDerivative (I.map axis) f
    MemLp A 2 (volume : Measure Space) ∧
      lpNorm A 2 volume ≤ lpNorm (iteratedFDeriv ℝ I.length f) 2 volume := by
  intro A
  have hPoint (x : Space) : ‖A x‖ ≤ ‖iteratedFDeriv ℝ I.length f x‖ := by
    have h := (iteratedFDeriv ℝ I.length f x).le_opNorm (fun i => axis (I.get i))
    rw [iteratedFDeriv_apply_coordinateWord _ _ hf x,List.ofFn_get] at h
    simpa only [show ∀ i : Fin I.length, ‖axis (I.get i)‖ = 1 from
      fun i => by simp [axis,PiLp.norm_single],Finset.prod_const_one,mul_one] using h
  have hA : Continuous A :=
    continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn).continuousOn
  exact ⟨hMem.of_le hA.aestronglyMeasurable (Eventually.of_forall hPoint),
    (lpNorm_mono_real hMem.norm hPoint).trans_eq (lpNorm_norm hMem.1 2)⟩

set_option maxHeartbeats 12500000 in
theorem exists_acousticFeedback_tame_of_physicalCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a R P N : ℝ}, 0 < R → 2 ≤ P → 0 < N →
    ∀ (t : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space) (m : ℕ), 0 < m →
    let V (x : Space) := v (t,x)
    let c₀ (x : Space) := c (t,x)
    let G (x : Space) := γ (t,x)
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ c₀ → ContDiff ℝ ∞ G →
    (∀ x, c₀ x ∈ Icc P⁻¹ P) →
    (∀ j ≤ m+1, MemLp (iteratedFDeriv ℝ j V) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j V) 2 volume ≤ N) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 (volume : Measure Space)) →
    (∀ j ≤ m, lpNorm (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 volume ≤ N) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j G) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j G) 2 volume ≤ N) →
    let g := conjugatingLogGradient a R
    let Qp (x : Space) := hilbertOperatorEntries B
      (weightedKineticPressureFeedback a R c v (t,x)-staticPressureFeedbackMap (g x))
    let Qs (x : Space) := hilbertOperatorEntries B
      (weightedKineticScalarFeedback a R c γ v (t,x)-staticScalarFeedbackMap (g x))
    let Qv (x : Space) := hilbertOperatorEntries B
      (weightedVelocityAcousticSource a R c γ v (t,x)-staticScalarFeedbackMap (g x))
    ∀ I : List (Fin 3), I.length ≤ m →
      let K := C*(1+(2:ℝ)^I.length*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)))*
        ((2+P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3))*N)
      let bounded (Q : Space → EuclideanSpace ℝ (ι × ι)) :=
        MemLp (orderedDerivative (I.map axis) Q) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) Q) 2 volume ≤ K
      bounded Qp ∧ bounded Qs ∧ bounded Qv := by
  obtain ⟨C,hC,hPerturbation⟩ := exists_physicalFeedback_perturbation_norm_bound B
  refine ⟨C,hC,?_⟩
  intro a R P N hR hP hN t c γ v m hm V c₀ G hV hc hG hr hV₂ hc₂ hcN hG₂ g Qp Qs Qv
  let C₀ := P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)
  let M := (2+C₀)*N
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hN₁ : N ≤ M := by
    have h : 1 ≤ 2+C₀ := by linarith only [hC₀]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h hN.le
  have hN₂ : 2*N ≤ M := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₀) hN.le
  have hNC : C₀*N ≤ M := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hN.le
  have hPos (x : Space) : c₀ x ≠ 0 :=
    (lt_of_lt_of_le (inv_pos.mpr (zero_lt_two.trans_le hP)) (hr x).1).ne'
  have hJ : ContDiff ℝ ∞ (fun x => velocityJacobian v (t,x)) := hV.fderiv_right (by simp)
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hSkew : ContDiff ℝ ∞ (fun x => velocitySkew v (t,x)) :=
    hJ.sub (adj.toContinuousLinearEquiv.contDiff.comp hJ)
  have hScaled : ContDiff ℝ ∞ (fun x => (2:ℝ) • velocityJacobian v (t,x)) := hJ.const_smul _
  refine hPerturbation hR (hN.le.trans hN₁) t c γ v hV hSkew hScaled
    ((hc.pow 3).sub contDiff_const) ((hc.inv hPos).sub contDiff_const)
    (hc.sub contDiff_const) hG ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hM,hBound⟩ := hV₂ I.length (hI.trans (Nat.le_succ _))
    have h := orderedCoordinate_norm_le_iterated hV I hM
    exact ⟨h.1,h.2.trans (hBound.trans hN₁)⟩
  · intro I hI
    obtain ⟨hM,hBound⟩ := hV₂ (I.length+1) (Nat.succ_le_succ hI)
    have h := lpNorm_velocitySkew_coordinate_le hV I hM
    exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_left hBound (by norm_num)).trans hN₂)⟩
  · intro I hI
    obtain ⟨hM,hBound⟩ := hV₂ (I.length+1) (Nat.succ_le_succ hI)
    have h := lpNorm_velocityJacobian_coordinate_le hV I hM
    have he : orderedDerivative (I.map axis) (fun x => (2:ℝ) • velocityJacobian v (t,x)) =
        (2:ℝ) • orderedDerivative (I.map axis) (fun x => velocityJacobian v (t,x)) := by
      funext x
      exact orderedDerivative_map isOpen_univ _ ((2:ℝ) • ContinuousLinearMap.id ℝ _)
        hJ.contDiffOn (mem_univ x)
    dsimp only
    rw [he]
    refine ⟨h.1.const_smul (2:ℝ),?_⟩
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (h.2.trans hBound) (by norm_num)).trans hN₂
  · intro I hI
    have h := lpNorm_positiveSound_power_coordinates (p := (3:ℝ)) (by norm_num) hP hc hr hm hN hc₂ hcN I hI
    rw [show (fun x => (c₀ x)^(3:ℝ)-1) = fun x => (c₀ x)^(3:ℕ)-1 from funext fun x =>
      congrArg (fun y : ℝ => y-1) (Real.rpow_natCast (c₀ x) 3)] at h
    exact ⟨h.1,h.2.trans hNC⟩
  · intro I hI
    have h := lpNorm_positiveSound_power_coordinates (p := (-1:ℝ)) (by norm_num) hP hc hr hm hN hc₂ hcN I hI
    simp only [Real.rpow_neg_one] at h
    exact ⟨h.1,h.2.trans hNC⟩
  · intro I hI
    have h := orderedCoordinate_norm_le_iterated (hc.sub contDiff_const) I (hc₂ I.length hI)
    exact ⟨h.1,h.2.trans ((hcN I.length hI).trans hN₁)⟩
  · intro I hI
    obtain ⟨hM,hBound⟩ := hG₂ I.length hI
    have h := orderedCoordinate_norm_le_iterated hG I hM
    exact ⟨h.1,h.2.trans (hBound.trans hN₁)⟩

set_option maxHeartbeats 8400000 in
/-- Every scalar coefficient in the actual principal flux remainders
has the same fixed low-order and single high-order input. -/
theorem lpNorm_acousticFluxCoefficient_words {P N : ℝ} (hP : 2 ≤ P) (hN : 0 < N)
    (c : Space → ℝ) (v : Space → Space) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hRange : ∀ x, c x ∈ Icc P⁻¹ P) {m : ℕ} (hm : 0 < m)
    (hC : ∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun x => c x-1)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => c x-1)) 2 volume ≤ N)
    (hV : ∀ j ≤ m, MemLp (iteratedFDeriv ℝ j v) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j v) 2 volume ≤ N)
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    let D := P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)*N
    let H (f : Space → ℝ) :=
      MemLp (orderedDerivative (I.map axis) f) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ D
    H (fun x => c x^3-1) ∧ H (fun x => (c x)⁻¹-1) ∧ ∀ i : Fin 3, H (fun x => v x i) := by
  intro D H
  have hc₁ := lpNorm_positiveSound_power_coordinates (p := (3:ℝ)) (by norm_num)
    hP hc hRange hm hN (fun j hj => (hC j hj).1) (fun j hj => (hC j hj).2) I hI
  have hc₂ := lpNorm_positiveSound_power_coordinates (p := (-1:ℝ)) (by norm_num)
    hP hc hRange hm hN (fun j hj => (hC j hj).1) (fun j hj => (hC j hj).2) I hI
  refine ⟨?_,?_,?_⟩
  · rw [show (fun x => (c x)^(3:ℝ)-1) = fun x => (c x)^(3:ℕ)-1 from funext fun x =>
      congrArg (fun y : ℝ => y-1) (Real.rpow_natCast (c x) 3)] at hc₁
    exact hc₁
  · simpa only [Real.rpow_neg_one] using hc₂
  · intro i
    let L := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      simpa only [L,PiLp.proj_apply,one_mul] using PiLp.norm_apply_le u i
    obtain ⟨hM,hBound⟩ := hV I.length hI
    obtain ⟨hM',hV'⟩ := orderedCoordinate_norm_le_iterated hv I hM
    have h := orderedDerivative_linearLp L hv (I.map axis) hM'
    have hN' : N ≤ D := by
      dsimp only [D]
      have hP₁ : 1 ≤ P := le_trans (by norm_num) hP
      exact le_mul_of_one_le_left hN.le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁) (Real.one_le_exp (by positivity)))
    refine ⟨h.1,h.2.trans ?_⟩
    exact ((mul_le_mul_of_nonneg_right hL lpNorm_nonneg).trans_eq (one_mul _)).trans
      (hV'.trans (hBound.trans hN'))

end ChaplyginBlowup.Acoustic
