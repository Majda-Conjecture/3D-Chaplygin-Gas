import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.CompactDataCutoffJets
import ChaplyginBlowup.ExteriorReciprocalJets
import ChaplyginBlowup.RadialEnvelope
import ChaplyginBlowup.SpatialCoefficientSupBound

/-! The exterior data used for the symmetric sound equations are the
sound speed and velocity of the actual Chapter 7 cutoff. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Gluing

open Acoustic Sobolev _root_.ChaplyginBlowup.Dyadic VectorPotential

private theorem exterior_word_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : HasCompactSupport f) (l : List Space) : HasCompactSupport (orderedDerivative l f) := by
  induction l with
  | nil => exact hf
  | cons e l ih => exact HasCompactSupport.fderiv_apply ℝ ih e

private theorem orderedJet_norm_tendsto_of_tensors {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → Space → E}
    (hu : ∀ k, ContDiff ℝ ∞ (u k)) (l : List Space)
    (hTensor : Tendsto (fun k => eLpNorm (iteratedFDeriv ℝ l.length (u k)) 2
      (volume : Measure Space)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (orderedDerivative l (u k)) 2 (volume : Measure Space)) atTop (𝓝 0) := by
  let C := ∏ i : Fin l.length, ‖l.get i‖
  have hC : 0 ≤ C := prod_nonneg (fun i _ => norm_nonneg _)
  have hUpper : Tendsto (fun k => ENNReal.ofReal C*
      eLpNorm (iteratedFDeriv ℝ l.length (u k)) 2 (volume : Measure Space)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto 0).comp hTensor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ => bot_le)) (Eventually.of_forall (fun k => ?_))
  rw [← Real.enorm_of_nonneg hC, ← eLpNorm_const_smul]
  apply eLpNorm_mono
  intro x
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hC,mul_comm]
  have h := (iteratedFDeriv ℝ l.length (u k) x).le_opNorm l.get
  rw [iteratedFDeriv_apply_directionWord l.length l.get (hu k) x,List.ofFn_get] at h
  exact h

set_option maxHeartbeats 12000000 in
/-- The actual exterior sound-speed data have compact support and the vanishing fifth-order energy required by the original Cauchy theorem. -/
theorem compactExteriorData_soundEnergy_tendsto_zero (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    {rMin : ℝ} (hrMin : 0 < rMin) (hDensity : ∀ x, rMin ≤ d.ρ x)
    (hv₂ : ∀ m, MemLp (iteratedFDeriv ℝ m d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ m, MemLp (iteratedFDeriv ℝ m (fun x => d.ρ x-1)) 2 (volume : Measure Space)) :
    let R (k : ℕ) := 8*((k:ℝ)+1)
    let q (k : ℕ) := compactExteriorData (R k) d
    let W (k : ℕ) (x : Space) := energyPairMap (((q k).ρ x)⁻¹-1,(q k).v x)
    (∀ k, ContDiff ℝ ∞ (W k) ∧ tsupport (W k) ⊆ Metric.closedBall (0:Space) (2*R k)) ∧
    Tendsto (fun k => ∑ j ∈ range 6, ((5:ℕ).choose j:ℝ)*∑ I : Fin j → Fin 3,
      ∫ x, ‖orderedDerivative (List.ofFn (fun i => axis (I i))) (W k) x‖^2) atTop (𝓝 0) := by
  intro R q W
  let μ : Measure Space := volume
  let χ (k : ℕ) (x : Space) := (1-outerCutoff (R k/8) x)*outerCutoff (R k) x
  let g (k : ℕ) (x : Space) := (q k).ρ x-1
  let v (k : ℕ) := (q k).v
  let c (k : ℕ) (x : Space) := ((q k).ρ x)⁻¹-1
  have hR (k : ℕ) : 0 < R k := by dsimp only [R]; positivity
  have hχ (k : ℕ) : ContDiff ℝ ∞ (χ k) :=
    (contDiff_const.sub (outerCutoff_smooth _)).mul (outerCutoff_smooth _)
  have hV (k : ℕ) : ContDiff ℝ ∞ (v k) := (hχ k).smul hv
  have hρs (k : ℕ) : ContDiff ℝ ∞ (q k).ρ := contDiff_const.add ((hχ k).mul hρ)
  have hG (k : ℕ) : ContDiff ℝ ∞ (g k) := (hρs k).sub contDiff_const
  have hPos (k : ℕ) (x : Space) : min rMin 1 ≤ (q k).ρ x := by
    have h1 := outerCutoff_range (R k/8) x
    have h2 := outerCutoff_range (R k) x
    have hχ₀ : 0 ≤ χ k x := mul_nonneg (sub_nonneg.mpr h1.2) h2.1
    have hχ₁ : χ k x ≤ 1 := by
      apply mul_le_one₀ (by linarith only [h1.1] : 1-outerCutoff (R k/8) x ≤ 1) h2.1 h2.2
    have hLow := mul_nonneg hχ₀ (sub_nonneg.mpr ((min_le_left rMin 1).trans (hDensity x)))
    have hOne := mul_nonneg (sub_nonneg.mpr hχ₁) (sub_nonneg.mpr (min_le_right rMin 1))
    change min rMin 1 ≤ 1+χ k x*(d.ρ x-1)
    nlinarith only [hLow,hOne]
  have hMin : 0 < min rMin 1 := lt_min hrMin zero_lt_one
  have hC (k : ℕ) : ContDiff ℝ ∞ (c k) :=
    ((hρs k).inv (fun x => (hMin.trans_le (hPos k x)).ne')).sub contDiff_const
  have hGcompact (k : ℕ) : HasCompactSupport (g k) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) (2*R k))
    intro x hx
    by_contra hn
    have hx' : 2*R k ≤ ‖x‖ := (lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hn)).le
    exact hx (by change (q k).ρ x-1 = 0; rw [(compactExteriorData_eq_equilibrium_outside (hR k) d hx').2,sub_self])
  have hGs (k : ℕ) (l : List Space) : ContDiff ℝ ∞ (orderedDerivative l (g k)) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hG k).contDiffOn)
  have hG₂ (k : ℕ) (l : List Space) : MemLp (orderedDerivative l (g k)) 2 μ :=
    (hGs k l).continuous.memLp_of_hasCompactSupport (exterior_word_support (hGcompact k) l)
  have hGzero (l : List Space) : Tendsto
      (fun k => eLpNorm (orderedDerivative l (g k)) 2 μ) atTop (𝓝 0) :=
    orderedJet_norm_tendsto_of_tensors hG l
      (compact_initialData_cutoff_jets_tendsto d hv hρ hv₂ hρ₂ l.length).2.2.2
  have hVzero (l : List Space) : Tendsto
      (fun k => eLpNorm (orderedDerivative l (v k)) 2 μ) atTop (𝓝 0) :=
    orderedJet_norm_tendsto_of_tensors hV l
      (compact_initialData_cutoff_jets_tendsto d hv hρ hv₂ hρ₂ l.length).2.2.1
  obtain ⟨D,hD,hSob⟩ := exists_twoDerivative_spatialCoefficient_sup_bound (E := ℝ)
  have hSmall (l : List Space) : ∀ᶠ k in atTop, lpNorm (orderedDerivative l (g k)) 2 μ ≤ 1 := by
    have hLim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hGzero l)
    have h := hLim.eventually_le_const (by simp : (0:ℝ≥0∞).toReal < 1)
    exact h.mono fun k hk => (toReal_eLpNorm (p := 2) (hG₂ k l).1).symm.le.trans hk
  have hCaps (l : List Space) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, ∀ x, ‖orderedDerivative l (q k).ρ x‖ ≤ C := by
    have h₁ : ∀ᶠ k in atTop, ∀ i : Fin 3, lpNorm (orderedDerivative (axis i::l) (g k)) 2 μ ≤ 1 :=
      Filter.eventually_all.mpr (fun i => hSmall (axis i::l))
    have h₂ : ∀ᶠ k in atTop, ∀ i : Fin 3, lpNorm (orderedDerivative (axis i::axis i::l) (g k)) 2 μ ≤ 1 :=
      Filter.eventually_all.mpr (fun i => hSmall (axis i::axis i::l))
    refine ⟨1+12*D,by positivity,?_⟩
    filter_upwards [hSmall l,h₁,h₂] with k hk hk₁ hk₂
    intro x
    have h := hSob (hGs k l) (hG₂ k l) (fun i => hG₂ k (axis i::l))
      (fun i => hG₂ k (axis i::axis i::l)) x
    have hS : ‖orderedDerivative l (g k) x‖ ≤ 12*D := h.trans (by
      rw [mul_comm (12:ℝ) D]
      apply mul_le_mul_of_nonneg_left _ hD.le
      calc
        _ ≤ ∑ _ : Fin 3, (4:ℝ) := sum_le_sum (fun i _ => by
          change lpNorm (orderedDerivative l (g k)) 2 μ +
            2*lpNorm (orderedDerivative (axis i::l) (g k)) 2 μ+
            lpNorm (orderedDerivative (axis i::axis i::l) (g k)) 2 μ ≤ 4
          linarith only [hk,hk₁ i,hk₂ i])
        _ = 12 := by norm_num)
    have he : (q k).ρ = fun y => 1+g k y := by funext y; dsimp only [g]; ring
    have hConst : ‖orderedDerivative l (fun _ : Space => (1:ℝ)) x‖ ≤ 1 := by
      rcases l with _|⟨e,l⟩
      · simp only [orderedDerivative,norm_one,le_refl]
      · rw [orderedDerivative_const_nonempty (1:ℝ) (e::l) (by simp)]
        simp
    rw [he,orderedDerivative_add isOpen_univ l contDiffOn_const (hG k).contDiffOn (mem_univ x)]
    exact (norm_add_le _ _).trans (add_le_add hConst hS)
  have hCzero := reciprocal_density_perturbation_jets_tendsto_zero (fun k => (q k).ρ) hMin hPos hρs hCaps hGzero
  have hW (k : ℕ) : ContDiff ℝ ∞ (W k) := energyPairMap.contDiff.comp ((hC k).prodMk (hV k))
  have hSupport (k : ℕ) : tsupport (W k) ⊆ Metric.closedBall (0:Space) (2*R k) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    have hx' : 2*R k ≤ ‖x‖ := (lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hn)).le
    obtain ⟨hvx,hρx⟩ := compactExteriorData_eq_equilibrium_outside (hR k) d hx'
    apply hx
    change energyPairMap (((q k).ρ x)⁻¹-1,(q k).v x) = 0
    rw [hvx,hρx,inv_one,sub_self]
    change energyPairMap 0 = 0
    exact energyPairMap.map_zero
  refine ⟨fun k => ⟨hW k,hSupport k⟩,?_⟩
  have hEnergy (l : List Space) : Tendsto
      (fun k => ∫ x, ‖orderedDerivative l (W k) x‖^2 ∂μ) atTop (𝓝 0) := by
    have h₁ (k : ℕ) : AEStronglyMeasurable (fun x => ‖orderedDerivative l (c k) x‖) μ :=
      (continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hC k).contDiffOn).continuousOn).norm.aestronglyMeasurable
    have h₂ (k : ℕ) : AEStronglyMeasurable (fun x => ‖orderedDerivative l (v k) x‖) μ :=
      (continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hV k).contDiffOn).continuousOn).norm.aestronglyMeasurable
    have hTendsto : Tendsto (fun k => eLpNorm (orderedDerivative l (W k)) 2 μ) atTop (𝓝 0) := by
      have hUpper : Tendsto (fun k => ‖energyPairMap‖ₑ*
          (eLpNorm (orderedDerivative l (c k)) 2 μ+eLpNorm (orderedDerivative l (v k)) 2 μ)) atTop (𝓝 0) := by
        have hz : Tendsto (fun k => eLpNorm (orderedDerivative l (c k)) 2 μ+
            eLpNorm (orderedDerivative l (v k)) 2 μ) atTop (𝓝 0) := by
          simpa only [add_zero] using (hCzero l).add (hVzero l)
        simpa only [Function.comp_def,mul_zero] using
          ((ENNReal.continuous_const_mul (enorm_ne_top (x := energyPairMap))).tendsto 0).comp hz
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
        (Eventually.of_forall fun _ => bot_le)
      refine Eventually.of_forall fun k => ?_
      calc
        _ ≤ eLpNorm (‖energyPairMap‖ • (fun x => ‖orderedDerivative l (c k) x‖+
            ‖orderedDerivative l (v k) x‖)) 2 μ := by
          apply eLpNorm_mono
          intro x
          have hx := mem_univ x
          rw [show orderedDerivative l (W k) x = energyPairMap
              (orderedDerivative l (c k) x, orderedDerivative l (v k) x) from
            (orderedDerivative_map isOpen_univ l energyPairMap
              ((hC k).prodMk (hV k)).contDiffOn hx).trans
                (congrArg energyPairMap (orderedDerivative_prod isOpen_univ l
                  (hC k).contDiffOn (hV k).contDiffOn hx))]
          apply (energyPairMap.le_opNorm _).trans
          rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (by positivity),Prod.norm_def]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        _ ≤ _ := by
          rw [eLpNorm_const_smul,enorm_norm]
          apply mul_le_mul_right
          simpa only [Pi.add_def,eLpNorm_norm] using eLpNorm_add_le (h₁ k) (h₂ k) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hEq (k : ℕ) : (∫ x, ‖orderedDerivative l (W k) x‖^2 ∂μ) =
        ((eLpNorm (orderedDerivative l (W k)) 2 μ)^2).toReal := by
      have hCont := continuousOn_univ.mp
        (orderedDerivative_contDiffOn isOpen_univ l (hW k).contDiffOn).continuousOn
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => sq_nonneg ‖orderedDerivative l (W k) x‖)
        ((hCont.norm.pow 2).aestronglyMeasurable),l2_square_integral]
      simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    have hs : Tendsto (fun k => (eLpNorm (orderedDerivative l (W k)) 2 μ)^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using ENNReal.Tendsto.pow (n := 2) hTendsto
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
    simpa only [Function.comp_def,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.toReal_zero,← hEq] using h
  simpa using tendsto_finsetSum (range 6) (fun j _ =>
    (tendsto_finsetSum (univ : Finset (Fin j → Fin 3)) (fun I _ =>
      hEnergy (List.ofFn (fun i => axis (I i))))).const_mul ((5:ℕ).choose j:ℝ))

end ChaplyginBlowup.Gluing
