import ChaplyginBlowup.GeneralProfilePhaseSpatialTrace
import ChaplyginBlowup.PhaseGraphClosedTimeProperties
import ChaplyginBlowup.ProfileMixedJetBudget

/-! Phase trace on each closed time layer of the original physical
field, including both faces. The input profile can already include
the radial weight and the linear acoustic fibre map. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 10000000 in
/-- An angular trace of the scaled time profile gives the physical
mixed derivative with the exact factor `freq^(i+m)`. -/
theorem profilePhaseGraph_closedPhysicalSlice_spatialJets_l2
    {T p A H R G D freq : ℝ} (hT : 0 < T) (hp : 0 < p) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hR : 1 ≤ R) (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq)
    (φ : SpaceTime → ℝ) (F : SpaceTime × ℝ → E) (t : Icc (0:ℝ) T) (i m : ℕ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i]) F
    let U := F ∘ phaseGraph freq φ
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let B := (2:ℝ)^15*A
    let C := Real.sqrt (2/p+2*p)*(H*R*Real.exp B)
    let Q := G*(D*(4*R)+2)*Real.exp B
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p) →
    (∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n A G) →
    (∀ n, eLpNorm (iteratedFDeriv ℝ n (fun y : Space × ℝ => P ((t,y.1),y.2))) 2 ν ≤
      ENNReal.ofReal (H*weight n A R)) →
    let jet := iteratedFDeriv ℝ m (profileSlabTimeSlice T U i t)
    MemLp jet 2 volume ∧ lpNorm jet 2 volume ≤ freq^(i+m)*(C*weight m B Q) := by
  intro S Ω P U ν B C Q hφ hF hPer hPhase hNorm jet
  let I := Icc (0:ℝ) T
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have hGraph : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hU : ContDiffOn ℝ ∞ U S := hF.comp hGraph (fun _ h => ⟨h,mem_univ _⟩)
  obtain ⟨hP,hPerP,_⟩ := phaseScaledTimeOperatorWithin_iterate_properties (I := I)
    (K := univ) isClosed_univ (r := freq⁻¹) (p := p) i hS hφ hF hPer (by simp)
  let A₀ (y : Space × ℝ) := P ((t,y.1),y.2)
  have hEmbed : ContDiff ℝ ∞ (fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have hA₀ : ContDiff ℝ ∞ A₀ := contDiffOn_univ.mp
    (hP.comp hEmbed.contDiffOn (fun y _ => ⟨⟨t.property,mem_univ y.1⟩,mem_univ y.2⟩))
  have hφt : ContDiff ℝ ∞ (fun x => φ (t,x)) := contDiffOn_univ.mp
    (hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  let f (x : Space) := A₀ (x,freq*φ (t,x))
  have hBound : eLpNorm (iteratedFDeriv ℝ m f) 2 volume ≤ ENNReal.ofReal (freq^m*(C*weight m B Q)) := by
    simpa only [one_smul,f,B,C,Q] using
      profilePhaseGraph_weighted_spatialJets_l2 volume hp hA hH hR hG hD hf (fun _ => 1) measurable_const
        hφt hA₀ (fun x => hPerP (t,x) ⟨t.property,mem_univ x⟩) hPhase
        (fun n => by simpa only [one_smul] using hNorm n) m
  have hIter : ∀ j (s : I) (x : Space),
      orderedDerivativeWithin S (List.replicate j ((1,0):SpaceTime)) U (s,x) =
        profileSlabTimeSlice T U j s x := by
    intro j
    induction j with
    | zero =>
      intro s x
      rfl
    | succ j ih =>
      intro s x
      let W := orderedDerivativeWithin S (List.replicate j ((1,0):SpaceTime)) U
      have hW := orderedDerivativeWithin_contDiffOn hS hU (List.replicate j ((1,0):SpaceTime))
      have hD := (hW.differentiableOn (by simp) (s,x) ⟨s.property,mem_univ x⟩).hasFDerivWithinAt
      have line : HasDerivWithinAt (fun r : ℝ => (r,x)) (1,0) I s :=
        (hasDerivAt_id (s:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (s:ℝ) I x)
      have hMap : MapsTo (fun r : ℝ => (r,x)) I S := fun _ hs => ⟨hs,mem_univ x⟩
      have hComp := hD.comp_hasDerivWithinAt (s:ℝ) line hMap
      have hEq : EqOn (fun r => W (r,x)) (fun r => iteratedDerivWithin j (fun r' => U (r',x)) I r) I :=
        fun r hr => ih ⟨r,hr⟩ x
      rw [List.replicate_succ,orderedDerivativeWithin,profileSlabTimeSlice,iteratedDerivWithin_succ]
      exact ((hComp.congr (fun r hr => (hEq hr).symm) (hEq s.property).symm).derivWithin
        (hI s s.property)).symm
  have hEq : profileSlabTimeSlice T U i t = freq^i • f := by
    funext x
    have hfpos := zero_lt_one.trans_le hf
    have h := phaseScaledTimeOperatorWithin_iterate_eval hS hfpos.ne' hφ hF i
      (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ x⟩)
    change (freq⁻¹)^i • orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) U (t,x) = f x at h
    rw [hIter i t x] at h
    have hCancel : freq^i*(freq⁻¹)^i = 1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hfpos.ne')]
    simpa only [Pi.smul_apply,smul_smul,hCancel,one_smul] using congrArg (freq^i • ·) h
  have hFc : ContDiff ℝ ∞ f := hA₀.comp (contDiff_id.prodMk (hφt.const_smul freq))
  have hMem : MemLp (iteratedFDeriv ℝ m f) 2 volume :=
    ⟨(hFc.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).aestronglyMeasurable,
      hBound.trans_lt ENNReal.ofReal_lt_top⟩
  have hPos := zero_le_one.trans hf
  have hNonneg : 0 ≤ freq^m*(C*weight m B Q) := by
    dsimp only [C,weight,Q]
    positivity
  have hLp : lpNorm (iteratedFDeriv ℝ m f) 2 volume ≤ freq^m*(C*weight m B Q) := by
    rwa [← ofReal_lpNorm hMem,ENNReal.ofReal_le_ofReal_iff hNonneg] at hBound
  have hJet : jet = freq^i • iteratedFDeriv ℝ m f := by
    change iteratedFDeriv ℝ m (profileSlabTimeSlice T U i t) = _
    rw [hEq]
    funext x
    exact iteratedFDeriv_const_smul_apply ((hFc.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffAt)
  rw [hJet]
  refine ⟨hMem.const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (pow_nonneg hPos _),pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hLp (pow_nonneg hPos _)

end ChaplyginBlowup.Acoustic
