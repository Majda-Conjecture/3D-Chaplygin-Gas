import ChaplyginBlowup.OuterSeedActualRadialFeedbackAtMach
import ChaplyginBlowup.OuterPhysicalCorrectionGradient
import ChaplyginBlowup.SeedClosedNewtonSolution

/-! Transfer the spatial radial envelope of the finite phase sum to its
actual Newton solution on the closed slab. Both radial moments use the
weight radius of the correction. -/

noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed
open Acoustic

/-- The spatial gradient envelope used for the initial layer in Section 6.5. -/
def SeedSpatialRadialEnvelope (T : ℝ) (budget : ℝ≥0∞) (f : Flow) : Prop :=
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  ∃ B : ℝ → ℝ, Measurable B ∧ AntitoneOn B (Ioi 0) ∧ (∀ r, 0 ≤ B r) ∧
    IntegrableOn B (Ioi 0) ∧
    eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ budget ∧
    ∀ (t : Icc (0:ℝ) T) (x : Space),
      ‖fderiv ℝ (f.v t) x‖+‖fderiv ℝ (fun y => (f.ρ t y)⁻¹) x‖ ≤ B ‖x‖

set_option maxHeartbeats 6000000 in
theorem ClosedSeedNewtonSolution.spatial_radial_envelope
    {T aw R err allowance budget : ℝ} {q : ℕ} {U : SpaceTime → SoundState}
    (seed : ClosedSeedNewtonSolution U T aw R err q)
    (ha : 1 < aw) (hR : 0 < R) (hTR : T ≤ R) (he : 0 ≤ err)
    (hPay : R*err ≤ allowance) (b0 : 0 ≤ budget) (hq : 1 ≤ q)
    (hU : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space)))
    (B : ℝ → ℝ) (meas : Measurable B) (mono : AntitoneOn B (Ioi 0)) (pos : ∀ r, 0 ≤ B r) :
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let A := 1+(aw-1)⁻¹+(1+(4*aw-1)⁻¹)^(1/4:ℝ)
    let D := (2:ℝ) • B+(6*err) • radialPowerEnvelope aw R
    (∀ t ∈ Ioo 0 T, ∀ x i,
      newtonFirstOrderCoefficients (fun z => (U z).snd) (fun z => (U z).fst) (t,x) i ≤ B ‖x‖) →
    eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ ENNReal.ofReal (budget/2) →
    Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ r, 0 ≤ D r) ∧
      IntegrableOn D (Ioi 0) ∧
      eLpNorm D 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 ν ≤ ENNReal.ofReal (budget+6*A*allowance) ∧
      ∀ (t : Icc (0:ℝ) T) (x : Space),
        ‖fderiv ℝ (seed.flow.v t) x‖+‖fderiv ℝ (fun y => (seed.flow.ρ t y)⁻¹) x‖ ≤ D ‖x‖ := by
  intro ν A D base budgetB
  let f := seed.flow
  let Z (z : SpaceTime) : SoundState := (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let J (F : SpaceTime → SoundState) (t : ℝ) (x : Space) :=
    ‖fderiv ℝ (fun y => (F (t,y)).fst) x‖+‖fderiv ℝ (fun y => (F (t,y)).snd) x‖
  let C := (2:ℝ) • B
  let d := 6*err
  have hT : 0 < T := seed.solves.positiveTime
  have aw0 := zero_le_one.trans ha.le
  have non : 0 ≤ d := by dsimp only [d]; positivity
  have MC : Measurable C := meas.const_smul 2
  have PC (r : ℝ) : 0 ≤ C r := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pos r)
  have AC : AntitoneOn C (Ioi 0) := fun _ hr _ hs h =>
    mul_le_mul_of_nonneg_left (mono hr hs h) (by norm_num : (0:ℝ) ≤ 2)
  have radial := preparedPacket_radialBudget_add_weightedCorrection (T := T) aw0 hR non C MC AC PC
    (fun z => C ‖z.2‖) (fun z => d*(conjugatingWeight aw R z.2)⁻¹)
    (fun _ _ x => by simp only [Real.norm_of_nonneg (PC ‖x‖),le_refl])
    (fun _ _ x => by
      have χ := conjugatingWeight_pos aw R x
      rw [Real.norm_of_nonneg (mul_nonneg non (inv_nonneg.mpr χ.le)),← mul_left_comm,
        mul_inv_cancel₀ χ.ne',mul_one])
  rcases radial with ⟨MD,AD,PD,_,estimate⟩
  let M (F : ℝ → ℝ) := eLpNorm F 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm F 4 ν
  change M D ≤ M C+ENNReal.ofReal d*M (radialPowerEnvelope aw R) at estimate
  have BC : M C ≤ ENNReal.ofReal budget := by
    rw [show M C = ENNReal.ofReal 2*M B from by
      simpa only [Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using radial_inverse_budget_smul T 2 B]
    exact (mul_le_mul_right budgetB (ENNReal.ofReal 2)).trans_eq (by
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring)
  have A0 : 0 ≤ A := by
    have a₁ : 0 ≤ aw-1 := sub_nonneg.mpr ha.le
    have a₄ : 0 ≤ 4*aw-1 := by linarith only [ha]
    dsimp only [A]
    positivity
  have BD : M D ≤ ENNReal.ofReal (budget+6*A*allowance) := by
    have tail := radialPowerEnvelope_inverseBudget_le ha hT.le hR hTR
    change M (radialPowerEnvelope aw R) ≤ ENNReal.ofReal (R*A) at tail
    apply estimate.trans
    refine (add_le_add BC (mul_le_mul_right tail (ENNReal.ofReal d))).trans ?_
    rw [← ENNReal.ofReal_mul non,← ENNReal.ofReal_add b0 (mul_nonneg non (mul_nonneg hR.le A0))]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add le_rfl
    calc
      d*(R*A) = (6*A)*(R*err) := by dsimp only [d]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPay (by positivity)
  have IID : IntegrableOn D (Ioi 0) :=
    memLp_one_iff_integrable.mp ⟨MD.aestronglyMeasurable,
      (le_self_add.trans_lt (BD.trans_lt ENNReal.ofReal_lt_top))⟩
  refine ⟨MD,AD,PD,IID,BD,?_⟩
  have slice {F : SpaceTime → SoundState} (sf : ContDiffOn ℝ ∞ F S) (t : I) :
      ContDiff ℝ ∞ (fun y => F (t,y)) :=
    contDiffOn_univ.mp (sf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y _ => ⟨t.property,mem_univ y⟩))
  have interior (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : J Z t x ≤ D ‖x‖ := by
    let t₀ : I := ⟨t,Ioo_subset_Icc_self ht⟩
    let w := seed.jet 0 t
    have sz := slice seed.closedSmooth t₀
    have su := slice hU t₀
    have eq : w = fun y => soundFibreEquiv (Z (t,y)-U (t,y)) := funext (seed.physicalError t₀)
    have sw : ContDiff ℝ ∞ w := eq ▸ (soundFibreEquiv.contDiff.comp (sz.sub su))
    have cap := weighted_coordinate_gradient_le_radial aw0 hR he w x
      (fun i => seed.weightedPointwise 0 [i] (by simpa only [List.length_cons,List.length_nil,
        Nat.zero_add] using hq) t₀ x)
    have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (P : SoundState → E) (Q : AcousticFibre →L[ℝ] E) (Qcap : ‖Q‖ ≤ 1)
        (eqGrad : (fun y => P (Z (t,y))) = (fun y => P (U (t,y)))+(fun y => Q (w y)))
        (sP : DifferentiableAt ℝ (fun y => P (U (t,y))) x)
        (hP : ‖fderiv ℝ (fun y => P (U (t,y))) x‖ ≤ B ‖x‖) :
        ‖fderiv ℝ (fun y => P (Z (t,y))) x‖ ≤ B ‖x‖+(3*err)*radialPowerEnvelope aw R ‖x‖ := by
      have sQ : DifferentiableAt ℝ (fun y => Q (w y)) x :=
        Q.differentiableAt.comp x (sw.differentiable (by simp) x)
      rw [eqGrad,fderiv_add sP sQ,
        show fderiv ℝ (fun y => Q (w y)) x = Q.comp (fderiv ℝ w x) from
          (Q.hasFDerivAt.comp x ((sw.differentiable (by simp) x).hasFDerivAt)).fderiv]
      exact (norm_add_le _ _).trans (add_le_add hP ((Q.opNorm_comp_le _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) Qcap).trans cap)))
    have huv : ‖fderiv ℝ (fun y => (U (t,y)).fst) x‖ ≤ B ‖x‖ := base t ht x (3:Fin 6)
    have huc : ‖fderiv ℝ (fun y => (U (t,y)).snd) x‖ ≤ B ‖x‖ := base t ht x (2:Fin 6)
    let V := WithLp.sndL 2 ℝ ℝ Space
    let W := WithLp.fstL 2 ℝ ℝ Space
    have vNorm : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun y =>
      (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y).trans_eq (one_mul _).symm
    have cNorm : ‖W‖ ≤ 1 := W.opNorm_le_bound zero_le_one fun y =>
      (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y).trans_eq (one_mul _).symm
    have vEq : (fun y => (Z (t,y)).fst) = (fun y => (U (t,y)).fst)+(fun y => V (w y)) := by
      funext y
      simp only [Pi.add_apply,eq]
      change (Z (t,y)).fst = (U (t,y)).fst+((Z (t,y)).fst-(U (t,y)).fst)
      abel
    have cEq : (fun y => (Z (t,y)).snd) = (fun y => (U (t,y)).snd)+(fun y => W (w y)) := by
      funext y
      simp only [Pi.add_apply,eq]
      change (Z (t,y)).snd = (U (t,y)).snd+((Z (t,y)).snd-(U (t,y)).snd)
      abel
    have bv := bound Prod.fst V vNorm vEq (su.fst.differentiable (by simp) x) huv
    have bc := bound Prod.snd W cNorm cEq (su.snd.differentiable (by simp) x) huc
    exact (add_le_add bv bc).trans_eq (by dsimp only [D, Pi.add_apply, Pi.smul_apply,smul_eq_mul]; ring)
  intro t x
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : SpaceTime → E}
      (hg : ContDiffOn ℝ ∞ g S) :
      ContinuousOn (fun s : ℝ => ‖fderiv ℝ (fun y => g (s,y)) x‖) I := by
    have c := (hg.fderivWithin unique (m := 0) (by norm_num)).continuousOn
    have cx := c.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => show (s,x) ∈ S from ⟨hs,mem_univ x⟩)
    exact ((cx.clm_comp continuousOn_const).norm).congr (fun s hs =>
      congrArg norm (fderiv_spaceSlice (hg.differentiableOn (by simp)) hs x))
  have ct : ContinuousOn (fun s => J Z s x) I :=
    (cont seed.closedSmooth.fst).add (cont seed.closedSmooth.snd)
  have cl : closure (Ioo (0:ℝ) T) = I := closure_Ioo hT.ne
  exact le_on_closure (fun s hs => interior s hs x) (cl.symm ▸ ct) continuousOn_const
    (cl.symm ▸ t.property)

end ChaplyginBlowup.Seed
