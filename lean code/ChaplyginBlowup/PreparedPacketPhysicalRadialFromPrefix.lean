import ChaplyginBlowup.PreparedPacketInteriorSpatialGradient
import ChaplyginBlowup.PreparedPacketExteriorSpatialGradient
import ChaplyginBlowup.PreparedPacketPhysicalRadialIncrement

/-! The actual corrected packet exports the three radial terms using its
completed prefix, transported support and own Newton correction. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 18000000 in
/-- The same finite physical packet and selected corrected state give
the spatial radial increment in the whole closed physical window. -/
theorem exists_spatialRadialIncrement_of_correctedPrefix :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T Tbudget a Rmean Rcorr ℓ L Peak freq Afast Dₐ Dφ F Dq : ℝ} {N q : ℕ}
      (hT : 0 < T) (ha : 1 < a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ Rmean) (hRc : 0 < Rcorr)
      (hf : 1 ≤ freq) (hN : 2 ≤ N) (hq : 1 ≤ q) (hPeak : 0 ≤ Peak)
      {X normal ampDir vOld : SpaceTime → Space} {K : Set Space} {cOld φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a Rmean N N X normal K (fun z => (vOld z,cOld z)) φ amp
        (fun z => (f z.2 • ampDir z.1,0)))
      (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
      (hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖)
      (hRpacket : 0 < (ℓ/2)*L)
      (cA : SpaceTime → ℝ) (vA : SpaceTime → Space)
      (u : Icc (0:ℝ) T → Space → AcousticFibre) (ζ : Fin 3 → ℝ → Space → AcousticFibre)
      {cNew : SpaceTime → ℝ} {vNew : SpaceTime → Space}
      (hPhysical : ∀ (t : Icc (0:ℝ) T) x, cNew (t,x) = (u t x).fst+1 ∧ vNew (t,x) = (u t x).snd)
      (hDifference : ∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-soundPerturbation vA cA (t,x))
      (hWord : ∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
        conjugatingWeight a Rcorr x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ freq^(-(N:ℝ)+Dq)),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      ContDiffOn ℝ 1 cA S → ContDiffOn ℝ 1 vA S → ContDiffOn ℝ 1 cOld S → ContDiffOn ℝ 1 vOld S →
      ContDiffOn ℝ 1 (fun z : SpaceTime => u (projIcc 0 T hT.le z.1) z.2) S →
      let Rpacket := (ℓ/2)*L
      let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
      let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
      let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
      let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
      let Z (z : SpaceTime) : SoundState := (vOld z,cOld z)+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
      EqOn (fun z => (vA z,cA z)) Z S →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖x‖ ≤ Rpacket →
        let z : SpaceTime := (t,x)
        DifferentiableAt ℝ ampDir z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
        ‖fderiv ℝ ampDir z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
        |deriv f (freq*φ z)| * ‖ampDir z‖*‖fderiv ℝ φ z‖ ≤ Afast) →
      let A := Afast+(F*Dₐ+10*C*(1+Dφ))*freq⁻¹
      let M := (2*H)*(freq^2)⁻¹
      let k := freq^(-(N:ℝ)+Dq)
      let χ := (Iio (2*Rpacket)).indicator (fun _ : ℝ => (1:ℝ))
      let b (r : ℝ) := A*χ r+M*radialPowerEnvelope a Rmean r+(6*k)*radialPowerEnvelope a Rcorr r
      let μ := (volume : Measure ℝ).restrict (Ioi 0)
      let budget (G : ℝ → ℝ) := eLpNorm G 1 μ+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm G 4 μ
      let powerCost (R : ℝ) := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
        (ENNReal.ofReal Tbudget)^(3/4:ℝ)*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
      Measurable b ∧ AntitoneOn b (Ioi 0) ∧ (∀ r, 0 ≤ b r) ∧ IntegrableOn b (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), b r) =
        A*(2*Rpacket)+M*(Rmean*(1+(a-1)⁻¹))+(6*k)*(Rcorr*(1+(a-1)⁻¹)) ∧
      budget b ≤ ENNReal.ofReal A*(ENNReal.ofReal (2*Rpacket)+
        (ENNReal.ofReal Tbudget)^(3/4:ℝ)*(ENNReal.ofReal (2*Rpacket))^(1/4:ℝ))+
        ENNReal.ofReal M*powerCost Rmean+ENNReal.ofReal (6*k)*powerCost Rcorr ∧
      ∀ (t : Icc (0:ℝ) T) x,
        ‖fderiv ℝ (fun y => cNew (t,y)-cOld (t,y)) x‖+
          ‖fderiv ℝ (fun y => vNew (t,y)-vOld (t,y)) x‖ ≤ b ‖x‖ := by
  obtain ⟨C₀,hC₀,outside⟩ := ClosedSoundProfilePrefix.spatialGradient_outside_packet
  refine ⟨C₀,hC₀,?_⟩
  intro T Tbudget a Rmean Rcorr ℓ L Peak freq Afast Dₐ Dφ F Dq N q hT ha ha' hR hRc hf hN hq hPeak
    X normal ampDir vOld K cOld φ f amp P hAmp Y hL hK hXY hX hRpacket cA vA u ζ cNew vNew
    hPhysical hDifference hWord S hcA hvA hcOld hvOld hu Rpacket Bword Bflow C H Z hApprox hLead
    A M k χ b μ budget powerCost
  have hCentre : (T/2) ∈ Ioo (0:ℝ) T := ⟨by positivity,by linarith only [hT]⟩
  obtain ⟨_,_,_,hₐ,hφ,hf₀,hfast⟩ := hLead (T/2) hCentre 0 (by simpa only [norm_zero] using hRpacket.le)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (P.preparedLevelReadouts hT hPeak hAmp).2.1
  have hH : 0 ≤ H := by
    have hSum : 0 ≤ ∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1) :=
      Finset.sum_nonneg fun i _ => add_nonneg (P.caps_nonneg i 0).1 (P.caps_nonneg i 1).1
    dsimp only [H,weight]
    have hr : 0 ≤ P.r := zero_le_one.trans P.radius_one_le
    positivity
  have hf' := zero_le_one.trans hf
  have hDₐ : 0 ≤ Dₐ := (norm_nonneg _).trans hₐ
  have hDφ : 0 ≤ Dφ := (norm_nonneg _).trans hφ
  have hF : 0 ≤ F := (abs_nonneg _).trans hf₀
  have hFast : 0 ≤ Afast :=
    (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans hfast
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) hH) (inv_nonneg.mpr (sq_nonneg _))
  have hk : 0 ≤ k := Real.rpow_nonneg hf' _
  have hAbs : |a| ≤ (3:ℝ)/2 := by rwa [abs_of_nonneg (zero_le_one.trans ha.le)]
  have hApproxDiff (t : Icc (0:ℝ) T) :
      Differentiable ℝ (fun y => cA (t,y)-cOld (t,y)) ∧ Differentiable ℝ (fun y => vA (t,y)-vOld (t,y)) := by
    have hEmbedding : ContDiff ℝ 1 (fun x : Space => ((t:ℝ),x)) := contDiff_const.prodMk contDiff_id
    have hMem : ∀ y : Space, (↑t,y) ∈ S := fun y => ⟨t.property,mem_univ y⟩
    exact ⟨((hcA.sub hcOld).comp_contDiff hEmbedding hMem).differentiable one_ne_zero,
      ((hvA.sub hvOld).comp_contDiff hEmbedding hMem).differentiable one_ne_zero⟩
  have hDiff (t : Icc (0:ℝ) T) : Differentiable ℝ (ζ 0 t) := by
    have hEmbedding : ContDiff ℝ 1 (fun x : Space => ((t:ℝ),x)) := contDiff_const.prodMk contDiff_id
    have hMem : ∀ y : Space, (↑t,y) ∈ S := fun y => ⟨t.property,mem_univ y⟩
    have hExact : Differentiable ℝ (u t) := by
      have hEq : ((fun z : SpaceTime => u (projIcc 0 T hT.le z.1) z.2) ∘
          (fun x : Space => ((t:ℝ),x))) = u t := by
        funext x
        change u (projIcc 0 T hT.le t) x = u t x
        rw [show projIcc 0 T hT.le t = t from projIcc_of_mem hT.le t.property]
      rw [← hEq]
      exact (hu.comp_contDiff hEmbedding hMem).differentiable one_ne_zero
    have hFinite : Differentiable ℝ (fun y : Space => soundPerturbation vA cA (t,y)) :=
      energyPairMap.differentiable.comp
        ((((hcA.comp_contDiff hEmbedding hMem).differentiable one_ne_zero).sub_const 1).prodMk
          ((hvA.comp_contDiff hEmbedding hMem).differentiable one_ne_zero))
    rw [show ζ 0 (t:ℝ) = (fun x => u t x-soundPerturbation vA cA (t,x)) from funext (hDifference t)]
    exact hExact.sub hFinite
  have hField (t : Icc (0:ℝ) T) x : (ζ 0 t x).fst = cNew (t,x)-cA (t,x) ∧
      (ζ 0 t x).snd = vNew (t,x)-vA (t,x) := by
    rw [hDifference t x,(hPhysical t x).1,(hPhysical t x).2]
    refine ⟨?_,rfl⟩
    change (u t x).fst-(cA (t,x)-1) = (u t x).fst+1-cA (t,x)
    ring
  exact preparedPacket_spatialRadialIncrement_of_actual_fields (Tbudget := Tbudget)
    ha (zero_lt_one.trans_le hR) hRc hRpacket hA hM hk (fun t => ζ 0 t) hDiff hField
    (fun i t x => hWord 0 [i] hq t x) hApproxDiff
    (P.spatialGradient_inside_packet_of_contDiffOn hT hf hN hPeak hAmp cA vA
      hcA hvA hcOld hvOld hApprox hLead)
    (outside hN P hT (zero_le_one.trans ha.le) hAbs hR hf Y hL hK hXY hX cA vA hApprox)

end ChaplyginBlowup.Acoustic
