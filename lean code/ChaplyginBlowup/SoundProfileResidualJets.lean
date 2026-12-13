import ChaplyginBlowup.SoundProfilePhaseRemainder

/-! Differentiation preserves the exact cancellation of the low-frequency
powers in the physical residual on the open phase region. -/

noncomputable section

open Set Finset Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

theorem soundSpace_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} {U : X → SoundState} {J : X → SoundJet}
    (hU : ContDiffOn ℝ ∞ U A) (hJ : ContDiffOn ℝ ∞ J A) :
    ContDiffOn ℝ ∞ (fun x => soundSpaceOperator (U x) (J x)) A := by
  have hV : ContDiffOn ℝ ∞ (fun x => J x (0,(U x).fst)) A :=
    hJ.clm_apply ((contDiffOn_const (c := (0:ℝ))).prodMk hU.fst)
  have hD (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => J x (0,axis i)) A :=
    hJ.clm_apply contDiffOn_const
  have hG : ContDiffOn ℝ ∞
      (fun x => ∑ i : Fin 3, (J x (0,axis i)).snd • axis i) A :=
    ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) => (hD i).snd.smul contDiffOn_const)
  have hDiv : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 3, (J x (0,axis i)).fst i) A :=
    ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn (hD i).fst)
  exact (hV.fst.sub (hU.snd.smul hG)).prodMk (hV.snd.sub (hU.snd.mul hDiv))

theorem soundSpaceOperator_contDiff :
    ContDiff ℝ ∞ (fun z : SoundState × SoundJet => soundSpaceOperator z.1 z.2) :=
  contDiffOn_univ.mp (soundSpace_contDiffOn contDiffOn_fst contDiffOn_snd)

set_option maxHeartbeats 5600000 in
theorem soundProfileCoefficient_contDiffOn {O : Set SpaceTime} (hO : IsOpen O) (N k : ℕ)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (soundProfileCoefficient N k Z φ V) (O ×ˢ (univ : Set ℝ)) := by
  let Ω := O ×ˢ (univ : Set ℝ)
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have h₁ : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω O := fun _ hw => hw.1
  have hBase := hZ.comp contDiff_fst.contDiffOn h₁
  have hBaseJet := (hZ.fderiv_of_isOpen hO (m := ∞) (by simp)).comp
    contDiff_fst.contDiffOn h₁
  have hPhase := (hφ.fderiv_of_isOpen hO (m := ∞) (by simp)).comp contDiff_fst.contDiffOn h₁
  let Y (j : ℕ) (w : SpaceTime × ℝ) := profileFastJet (V j) w (fderiv ℝ φ w.1)
  have hD (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (fderiv ℝ (V j)) Ω :=
    (hV j hj).fderiv_of_isOpen hΩ (m := ∞) (by simp)
  have hY (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (Y j) Ω :=
    hPhase.smulRight ((hD j hj).clm_apply contDiffOn_const)
  have hS (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (profileSlowJet (V j)) Ω :=
    (hD j hj).clm_comp contDiffOn_const
  have hL (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (profileLinearized Z (V j)) Ω := by
    unfold profileLinearized soundJetResidual
    exact (((hS j hj).clm_apply contDiffOn_const).add (soundSpace_contDiffOn hBase (hS j hj))).add
      (soundSpace_contDiffOn (hV j hj) hBaseJet)
  have hPairs {n : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs 1 N n) :
      ij.1 ∈ Finset.Icc 1 N ∧ ij.2 ∈ Finset.Icc 1 N :=
    mem_product.mp (mem_filter.mp hi).1
  unfold soundProfileCoefficient profileResidualCoefficient
  exact (((ContDiffOn.sum (fun j hj => hL j (mem_filter.mp hj).1)).add
    (ContDiffOn.sum (fun j hj =>
      ((hY j (mem_filter.mp hj).1).clm_apply contDiffOn_const).add
        (soundSpace_contDiffOn hBase (hY j (mem_filter.mp hj).1))))).add
    (ContDiffOn.sum (fun ij hij => soundSpace_contDiffOn (hV ij.1 (hPairs hij).1)
      (hS ij.2 (hPairs hij).2)))).add
    (ContDiffOn.sum (fun ij hij => soundSpace_contDiffOn (hV ij.1 (hPairs hij).1)
      (hY ij.2 (hPairs hij).2)))

set_option maxHeartbeats 8200000 in
theorem soundResidual_profile_jet_remainder {O : Set SpaceTime} (hO : IsOpen O)
    (N m : ℕ) {freq : ℝ} (hf : 1 ≤ freq)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O)
    (hCancel : ∀ k < N, Set.EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ))) :
    let U (w : SpaceTime) := Z w+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ w)
    let C (k : ℕ) := soundProfileCoefficient N k Z φ V ∘ phaseGraph freq φ
    ‖iteratedFDeriv ℝ m (fun w => soundResidual (fun x => (U x).fst) (fun x => (U x).snd) w -
      soundResidual (fun x => (Z x).fst) (fun x => (Z x).snd) w) z‖ ≤
      (freq⁻¹)^N*∑ k ∈ range (2*N+1), ‖iteratedFDeriv ℝ m (C k) z‖ := by
  intro U C
  let B (w : SpaceTime) := soundResidual (fun x => (Z x).fst) (fun x => (Z x).snd) w
  let R (w : SpaceTime) := soundResidual (fun x => (U x).fst) (fun x => (U x).snd) w-B w
  have hG : ContDiffOn ℝ ∞ (phaseGraph freq φ) O :=
    contDiffOn_id.prodMk (hφ.const_smul freq)
  have hMaps : MapsTo (phaseGraph freq φ) O (O ×ˢ (univ : Set ℝ)) := fun _ hx => ⟨hx,mem_univ _⟩
  have hC (k : ℕ) : ContDiffAt ℝ m (C k) z := by
    have h : ContDiffOn ℝ ∞ (C k) O :=
      (soundProfileCoefficient_contDiffOn hO N k hZ hφ hV).comp hG hMaps
    exact (h.contDiffAt (hO.mem_nhds hz)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hExact := soundResidual_eqOn_profilePowers hO N (zero_lt_one.trans_le hf).ne'
    (hZ.of_le (by simp)) (hφ.of_le (by simp)) (fun j hj => (hV j hj).of_le (by simp))
  have hEq : R =ᶠ[𝓝 z] (fun w => ∑ k ∈ range (2*N+1), (freq⁻¹)^k • C k w) :=
    Filter.mem_of_superset (hO.mem_nhds hz) (fun w hw => by
      have h := hExact hw
      change soundResidual (fun x => (U x).fst) (fun x => (U x).snd) w =
        B w + ∑ k ∈ range (2*N+1), (freq⁻¹)^k • C k w at h
      change soundResidual (fun x => (U x).fst) (fun x => (U x).snd) w-B w = _
      rw [h,add_sub_cancel_left])
  have hD₀ (k : ℕ) (hk : k < N) : iteratedFDeriv ℝ m (C k) z = 0 := by
    have h : C k =ᶠ[𝓝 z] (0 : SpaceTime → SoundState) :=
      Filter.mem_of_superset (hO.mem_nhds hz) (fun w hw => hCancel k hk (hMaps hw))
    simpa only [iteratedFDeriv_zero,Pi.zero_apply] using (h.iteratedFDeriv ℝ m).eq_of_nhds
  change ‖iteratedFDeriv ℝ m R z‖ ≤ _
  rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun k _ => (hC k).const_smul ((freq⁻¹)^k))]
  have hSmul (k : ℕ) : iteratedFDeriv ℝ m (fun w => (freq⁻¹)^k • C k w) z =
      (freq⁻¹)^k • iteratedFDeriv ℝ m (C k) z :=
    iteratedFDeriv_const_smul_apply' (hC k)
  simp_rw [hSmul]
  apply finite_profile_remainder_le (range (2*N+1)) (fun k : ℕ => k)
    (fun k => iteratedFDeriv ℝ m (C k) z)
    (inv_nonneg.mpr (zero_le_one.trans hf)) (inv_le_one_of_one_le₀ hf) N
  intro k hk
  exact sum_eq_zero fun j hj => hD₀ j (by rw [(mem_filter.mp hj).2]; exact hk)

end ChaplyginBlowup.Acoustic
