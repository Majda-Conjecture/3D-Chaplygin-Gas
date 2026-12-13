import ChaplyginBlowup.SoundProfileMeanFirstOrderSum
import ChaplyginBlowup.SoundProfilePhaseGraphOutsideSpacetime
import ChaplyginBlowup.PreparedPacketExteriorCoefficients
import ChaplyginBlowup.ManuscriptNewtonFirstOrderEnvelopeVariation

/-! The difference of the actual packet and parent Newton coefficients
has the mean's weighted first-order size outside the transported packet. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 12000000 in
theorem ClosedSoundProfilePrefix.firstOrderCoefficients_outside_packet
    : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq d V Kc : ℝ} {N : ℕ} (hN : 2 ≤ N)
      {X normal : SpaceTime → Space} {K : Set Space} {v : SpaceTime → Space} {c φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp lead)
      (hT : 0 < T) (ha : 0 ≤ a) (ha' : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq) (hd : 0 < d)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
      (hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖)
      (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
      let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
      EqOn (fun z => (v₁ z,c₁ z)) U S →
      ∀ (t : ℝ), t ∈ Ioo 0 T → ∀ x : Space, (ℓ/2)*L < ‖x‖ →
      let z : SpaceTime := (t,x)
      DifferentiableAt ℝ c z → DifferentiableAt ℝ v z → d ≤ c z → d ≤ c₁ z →
      ‖v z‖ ≤ V → ‖v₁ z‖ ≤ V → ‖fderiv ℝ c z‖ ≤ Kc →
      ‖newtonFirstOrderCoefficients c₁ v₁ z-newtonFirstOrderCoefficients c v z‖ ≤
        ((5+(1+V+Kc)/d+Kc*(1+V)/d^2)*H)*((freq^2)⁻¹*radialPowerEnvelope a R ‖x‖) := by
  obtain ⟨C₀,hC₀,mean⟩ := ClosedSoundProfilePrefix.meanSum_firstOrder_weightedJets
  refine ⟨C₀,hC₀,?_⟩
  intro T a R ℓ L freq d V Kc N hN X normal K v c φ amp lead P hT ha ha' hR hf hd Y hL hK hXY hX c₁ v₁
    S U H hRep t ht x hx z hc hv hd₀ hd₁ hV₀ hV₁ hKc
  let χ := conjugatingWeight a R x
  let δ := H*(freq^2)⁻¹
  let G := 5+(1+V+Kc)/d+Kc*(1+V)/d^2
  let M (q : SpaceTime) := ∑ i ∈ Finset.Icc 2 N, (freq⁻¹)^i • P.mean i q
  let s (q : SpaceTime) := (M q).snd
  let w (q : SpaceTime) := (M q).fst
  let t' : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
  have hOpen : IsOpen (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hzOpen : z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) := ⟨ht,mem_univ x⟩
  have hSlab : S ∈ 𝓝 z := Filter.mem_of_superset (hOpen.mem_nhds hzOpen)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  obtain ⟨hM,hJets⟩ := mean P hT ha' hR hf
  have hMd : DifferentiableAt ℝ M z := (hM.contDiffAt hSlab).differentiableAt (by simp)
  have hU : U =ᶠ[𝓝[S] z] (fun q : SpaceTime => (v q,c q)+
      ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • P.mean i q) :=
    P.phaseGraph_eventuallyEq_mean_outside_packetWithin (freq := freq) Y hL hK hXY hX z hx
  rw [nhdsWithin_eq_nhds.mpr hSlab] at hU
  have hSum : (fun q : SpaceTime => (v q,c q)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • P.mean i q) =
      (fun q : SpaceTime => (v q,c q)+M q) := by
    have hSet : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    funext q
    dsimp only [M]
    rw [hSet,Finset.sum_insert (by simp [Finset.mem_Icc]),P.mean_first_zero,Pi.zero_apply,smul_zero,zero_add]
  rw [hSum] at hU
  have hNear : (fun q => (v₁ q,c₁ q)) =ᶠ[𝓝 z] U := by
    filter_upwards [hSlab] with q hq
    exact hRep hq
  have hState := hNear.trans hU
  have hS : c₁ =ᶠ[𝓝 z] c+s := hState.fun_comp Prod.snd
  have hW : v₁ =ᶠ[𝓝 z] v+w := hState.fun_comp Prod.fst
  have hCoeff := newtonFirstOrderCoefficients_eq_of_eventuallyEq hS hW
  have hχ := conjugatingWeight_pos a R x
  obtain ⟨hVal,hDer⟩ := hJets t' x
  change χ*‖M z‖ ≤ δ at hVal
  change χ*‖fderivWithin ℝ M S z‖ ≤ δ at hDer
  have hUD : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  rw [hMd.fderivWithin (hUD z ⟨t'.property,mem_univ x⟩)] at hDer
  have hδ := (mul_nonneg hχ.le (norm_nonneg _)).trans hVal
  have hDs : ‖fderiv ℝ s z‖ ≤ ‖fderiv ℝ M z‖ := by
    change ‖fderiv ℝ ((snd ℝ Space ℝ) ∘ M) z‖ ≤ _
    rw [(snd ℝ Space ℝ).hasFDerivAt.comp z hMd.hasFDerivAt |>.fderiv]
    exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))
  have hDw : ‖fderiv ℝ w z‖ ≤ ‖fderiv ℝ M z‖ := by
    change ‖fderiv ℝ ((fst ℝ Space ℝ) ∘ M) z‖ ≤ _
    rw [(fst ℝ Space ℝ).hasFDerivAt.comp z hMd.hasFDerivAt |>.fderiv]
    exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
  have hMain := weighted_newtonFirstOrderCoefficients_add_sub_le (a := a) (R := R) hc hMd.snd hv hMd.fst hd
    hd₀ (hS.eq_of_nhds ▸ hd₁) hV₀ (hW.eq_of_nhds ▸ hV₁) hKc hδ
    ((mul_le_mul_of_nonneg_left (norm_snd_le (M z)) hχ.le).trans hVal)
    ((mul_le_mul_of_nonneg_left (norm_fst_le (M z)) hχ.le).trans hVal)
    ((mul_le_mul_of_nonneg_left hDs hχ.le).trans hDer) ((mul_le_mul_of_nonneg_left hDw hχ.le).trans hDer)
  change χ*‖newtonFirstOrderCoefficients (c+s) (v+w) z-newtonFirstOrderCoefficients c v z‖ ≤ G*δ at hMain
  have hSize : ‖newtonFirstOrderCoefficients c₁ v₁ z-newtonFirstOrderCoefficients c v z‖ ≤ (G*δ)*χ⁻¹ := by
    rw [hCoeff,← div_eq_mul_inv]
    exact (le_div_iff₀ hχ).mpr ((mul_comm _ _).le.trans hMain)
  have hPos : 0 ≤ G*δ := (mul_nonneg hχ.le (norm_nonneg _)).trans hMain
  refine hSize.trans ?_
  calc
    _ ≤ (G*δ)*radialPowerEnvelope a R ‖x‖ := mul_le_mul_of_nonneg_left
      (inverse_conjugatingWeight_le_radialPowerEnvelope ha (zero_lt_one.trans_le hR) x) hPos
    _ = _ := by dsimp only [δ]; ring

end ChaplyginBlowup.Acoustic
