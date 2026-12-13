import ChaplyginBlowup.SoundProfileActualPacketFirstOrder

/-! The original fast derivative and the finite higher profiles bound
the physical gradient on the packet, including the closed time faces. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private theorem norm_spatialDerivative_le_slab {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} {T t : ℝ} {x : Space}
    {S : Set SpaceTime} (hS : S = Icc 0 T ×ˢ (univ : Set Space))
    (ht : t ∈ Icc 0 T) (h : DifferentiableWithinAt ℝ f S (t,x)) :
    ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ ‖fderivWithin ℝ f S (t,x)‖ := by
  have hEmb : HasFDerivAt (fun y : Space => (t,y)) (inr ℝ ℝ Space) x :=
    hasFDerivAt_prodMk_right t x
  have hMap : MapsTo (fun y : Space => (t,y)) univ S := by
    rw [hS]
    exact fun y _ => ⟨ht,mem_univ y⟩
  have hComp := h.hasFDerivWithinAt.comp x hEmb.hasFDerivWithinAt hMap
  rw [show fderiv ℝ (fun y => f (t,y)) x = (fderivWithin ℝ f S (t,x)).comp (inr ℝ ℝ Space) from
    (hasFDerivWithinAt_univ.mp hComp).fderiv]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ ℝ Space))

set_option maxHeartbeats 19000000 in
/-- Read the original leading derivative and the `freq⁻¹` higher-profile
cost on the same approximate state, and transfer the bound to both time faces. -/
theorem ClosedSoundProfilePrefix.spatialGradient_inside_packet_of_contDiffOn
    {T a R Peak freq Rpacket Afast Dₐ Dφ F : ℝ} {N : ℕ}
    {X normal ampDir vOld : SpaceTime → Space} {K : Set Space} {cOld φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (vOld z,cOld z)) φ amp
      (fun z => (f z.2 • ampDir z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hN : 2 ≤ N) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (cA : SpaceTime → ℝ) (vA : SpaceTime → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ 1 cA S → ContDiffOn ℝ 1 vA S →
      ContDiffOn ℝ 1 cOld S → ContDiffOn ℝ 1 vOld S →
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let U (z : SpaceTime) := ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
      (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    EqOn (fun z => (vA z,cA z)) (fun z => (vOld z,cOld z)+U z) S →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖x‖ ≤ Rpacket →
      let z : SpaceTime := (t,x)
      DifferentiableAt ℝ ampDir z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
      ‖fderiv ℝ ampDir z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
      |deriv f (freq*φ z)| * ‖ampDir z‖*‖fderiv ℝ φ z‖ ≤ Afast) →
    ∀ (t : Icc (0:ℝ) T) x, ‖x‖ ≤ Rpacket →
      ‖fderiv ℝ (fun y => cA (t,y)-cOld (t,y)) x‖+
        ‖fderiv ℝ (fun y => vA (t,y)-vOld (t,y)) x‖ ≤
        Afast+(F*Dₐ+10*C*(1+Dφ))*freq⁻¹ := by
  intro S hcA hvA hcOld hvOld Bword Bflow C U hApprox hLead t x hx
  let cd (z : SpaceTime) := cA z-cOld z
  let vd (z : SpaceTime) := vA z-vOld z
  let cap := Afast+(F*Dₐ+10*C*(1+Dφ))*freq⁻¹
  have hc : ContDiffOn ℝ 1 cd S := hcA.sub hcOld
  have hv : ContDiffOn ℝ 1 vd S := hvA.sub hvOld
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (P.preparedLevelReadouts hT hPeak hAmp).2.1
  have hFreq := inv_nonneg.mpr (zero_le_one.trans hf)
  have hInside (τ : ℝ) (hτ : τ ∈ Ioo 0 T) :
      ‖fderivWithin ℝ cd S (τ,x)‖+‖fderivWithin ℝ vd S (τ,x)‖ ≤ cap := by
    let z : SpaceTime := (τ,x)
    obtain ⟨ha,hφ,hFdiff,hDₐ,hDφ,hF,hFast⟩ := hLead τ hτ x hx
    obtain ⟨_,_,_,_,hDu,hDs⟩ := P.actualPacket_firstOrder hN hT hf hPeak hAmp τ hτ x
      ha hφ hFdiff le_rfl hDₐ le_rfl hF le_rfl
    have hSlab : S ∈ 𝓝 z :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show z ∈ Ioo 0 T ×ˢ (univ : Set Space) from ⟨hτ,mem_univ x⟩))
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hNear : (fun z => (vd z,cd z)) =ᶠ[𝓝 z] U := by
      filter_upwards [hSlab] with y hy
      have h := hApprox hy
      apply Prod.ext
      · change vA y-vOld y = (U y).fst
        rw [show vA y = vOld y+(U y).fst from congrArg Prod.fst h]
        abel
      · change cA y-cOld y = (U y).snd
        rw [show cA y = cOld y+(U y).snd from congrArg Prod.snd h]
        abel
    rw [fderivWithin_of_mem_nhds hSlab,fderivWithin_of_mem_nhds hSlab]
    change ‖fderiv ℝ cd z‖+‖fderiv ℝ vd z‖ ≤ cap
    have hCd : fderiv ℝ cd z = fderiv ℝ (fun y => (U y).snd) z := (hNear.fun_comp Prod.snd).fderiv_eq
    have hVd : fderiv ℝ vd z = fderiv ℝ (fun y => (U y).fst) z := (hNear.fun_comp Prod.fst).fderiv_eq
    rw [hCd,hVd]
    let fast := |deriv f (freq*φ z)| * ‖ampDir z‖*‖fderiv ℝ φ z‖
    let slow := (5*C)*(1+‖fderiv ℝ φ z‖)*freq⁻¹
    calc
      _ ≤ slow+(F*Dₐ*freq⁻¹+fast+slow) := add_le_add hDs hDu
      _ = fast+(F*Dₐ+10*C*(1+‖fderiv ℝ φ z‖))*freq⁻¹ := by dsimp only [slow]; ring
      _ ≤ cap := add_le_add hFast (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDφ) (by positivity))) hFreq)
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hTime : MapsTo (fun τ : ℝ => (τ,x)) (Icc 0 T) S := fun _ hτ => ⟨hτ,mem_univ x⟩
  have hLine : ContinuousOn (fun τ : ℝ => (τ,x)) (Icc 0 T) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hCont : ContinuousOn
      (fun τ : ℝ => ‖fderivWithin ℝ cd S (τ,x)‖+‖fderivWithin ℝ vd S (τ,x)‖) (Icc 0 T) :=
    (((hc.continuousOn_fderivWithin hUnique le_rfl).comp hLine hTime).norm).add
      (((hv.continuousOn_fderivWithin hUnique le_rfl).comp hLine hTime).norm)
  have hContClosure : ContinuousOn
      (fun τ : ℝ => ‖fderivWithin ℝ cd S (τ,x)‖+‖fderivWithin ℝ vd S (τ,x)‖) (closure (Ioo 0 T)) := by
    simpa only [closure_Ioo hT.ne] using hCont
  have hClosed := le_on_closure hInside hContClosure continuousOn_const
    (show (t:ℝ) ∈ closure (Ioo 0 T) by rw [closure_Ioo hT.ne]; exact t.property)
  have hz : (↑t,x) ∈ S := ⟨t.property,mem_univ x⟩
  exact (add_le_add
    (norm_spatialDerivative_le_slab rfl t.property (hc.differentiableOn one_ne_zero _ hz))
    (norm_spatialDerivative_le_slab rfl t.property (hv.differentiableOn one_ne_zero _ hz))).trans hClosed

/-- The interior spatial gradient estimate for ambient smooth representatives. -/
theorem ClosedSoundProfilePrefix.spatialGradient_inside_packet
    {T a R Peak freq Rpacket Afast Dₐ Dφ F : ℝ} {N : ℕ}
    {X normal ampDir vOld : SpaceTime → Space} {K : Set Space} {cOld φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (vOld z,cOld z)) φ amp
      (fun z => (f z.2 • ampDir z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hN : 2 ≤ N) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (cA : SpaceTime → ℝ) (vA : SpaceTime → Space)
    (hcA : ContDiff ℝ 1 cA) (hvA : ContDiff ℝ 1 vA)
    (hcOld : ContDiff ℝ 1 cOld) (hvOld : ContDiff ℝ 1 vOld) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let U (z : SpaceTime) := ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
      (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    EqOn (fun z => (vA z,cA z)) (fun z => (vOld z,cOld z)+U z) S →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖x‖ ≤ Rpacket →
      let z : SpaceTime := (t,x)
      DifferentiableAt ℝ ampDir z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
      ‖fderiv ℝ ampDir z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
      |deriv f (freq*φ z)| * ‖ampDir z‖*‖fderiv ℝ φ z‖ ≤ Afast) →
    ∀ (t : Icc (0:ℝ) T) x, ‖x‖ ≤ Rpacket →
      ‖fderiv ℝ (fun y => cA (t,y)-cOld (t,y)) x‖+
        ‖fderiv ℝ (fun y => vA (t,y)-vOld (t,y)) x‖ ≤
        Afast+(F*Dₐ+10*C*(1+Dφ))*freq⁻¹ := by
  exact P.spatialGradient_inside_packet_of_contDiffOn hT hf hN hPeak hAmp cA vA
    hcA.contDiffOn hvA.contDiffOn hcOld.contDiffOn hvOld.contDiffOn

end ChaplyginBlowup.Acoustic
