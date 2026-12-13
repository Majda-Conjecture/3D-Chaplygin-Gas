import ChaplyginBlowup.ConjugatingOrderedWordL2
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.TransversePhysicalEssentialBound
import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget

/-! Apply the ordinary spatial Sobolev embedding to the actual weight
times a spatial derivative. The angularly constant profile keeps the
spatial weight and spends two spatial derivatives. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight Ray

set_option maxHeartbeats 14500000 in
theorem exists_weightedSpatialWord_pointwise_le_of_orderedWordL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ Cemb : ℝ, 0 < Cemb ∧
    ∀ {a R A r C : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hA : 0 ≤ A)
      (hr : 1 ≤ r) (hC : 0 ≤ C) {u : Space → E} (hu : ContDiff ℝ ∞ u) (w : List (Fin 3)),
      let χ := conjugatingWeight a R
      let μ := densityMeasure (fun x : Space => (χ x)^2)
      (∀ j ≤ w.length+2, let U (x : Space) := orderedWordJet axis u x j
        MemLp U 2 μ ∧ lpNorm U 2 μ ≤ C*weight j A r) →
      ∀ x, χ x*‖orderedDerivative (w.map axis) u x‖ ≤ Cemb*C*weight (w.length+2) (max A 33) r := by
  obtain ⟨B,hB,embedding⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  refine ⟨108*B,by positivity,?_⟩
  intro a R A r C ha hR hA hr hC u hu w χ μ hU x
  let D := orderedDerivative (w.map axis) u
  let g (y : Space) := χ y • D y
  let cap := (9*C)*weight (2+w.length) (max A 33) r
  have hD : ContDiff ℝ ∞ D := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hu.contDiffOn)
  have hχ := conjugatingWeight_contDiff a R
  have hg : ContDiff ℝ ∞ g := hχ.smul hD
  have hShift (j : ℕ) (hj : j ≤ 2) (y : Space) :
      ‖orderedWordJet axis D y j‖ ≤ 3*‖orderedWordJet axis u y (j+w.length)‖ := by
    let M := ‖orderedWordJet axis u y (j+w.length)‖
    have hOne (v : Fin j → Fin 3) : ‖orderedWordJet axis D y j v‖ ≤ M := by
      let l := List.ofFn v++w
      have hl : l.length = j+w.length := by simp [l]
      let z : Fin (j+w.length) → Fin 3 := fun i => l.get (i.cast hl.symm)
      have he : List.ofFn z = l := by
        dsimp only [z]
        simpa only [hl,Fin.cast_eq_self] using (List.ofFn_get l)
      have hEq : orderedWordJet axis D y j v = orderedWordJet axis u y (j+w.length) z := by
        change orderedDerivative (List.ofFn (axis ∘ v)) D y =
          orderedDerivative (List.ofFn (axis ∘ z)) u y
        simp only [← List.map_ofFn,he,l,List.map_append,orderedDerivative_append_eq,D]
      rw [hEq]
      exact PiLp.norm_apply_le _ _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*M)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _v : (Fin j → Fin 3), M^2 := sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hOne v) _
      _ = (3:ℝ)^j*M^2 := by simp [Fintype.card_fun]
      _ ≤ (3*M)^2 := by
        have h₃ : (3:ℝ)^j ≤ 9 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg M)]
  have hJet (j : ℕ) (hj : j ≤ 2) :
      MemLp (fun y => orderedWordJet axis D y j) 2 μ ∧
        lpNorm (fun y => orderedWordJet axis D y j) 2 μ ≤ (3*C)*weight (j+w.length) A r := by
    have hSmooth : Continuous (fun y => orderedWordJet axis D y j) := by
      simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hD j
    obtain ⟨hLp,hBound⟩ := hU (j+w.length) (by omega)
    have hBig := hLp.norm.const_smul (3:ℝ)
    have hDom : MemLp (fun y => orderedWordJet axis D y j) 2 μ :=
      hBig.mono' hSmooth.aestronglyMeasurable (Eventually.of_forall (hShift j hj))
    have hRead := lpNorm_mono_real hBig (hShift j hj)
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),lpNorm_norm hLp.aestronglyMeasurable] at hRead
    exact ⟨hDom,hRead.trans ((mul_le_mul_of_nonneg_left hBound (by norm_num)).trans_eq (by ring))⟩
  have hWeighted (j : ℕ) (hj : j ≤ 2) : MemLp (fun y => orderedWordJet axis g y j) 2 volume ∧
      lpNorm (fun y => orderedWordJet axis g y j) 2 volume ≤ cap := by
    have h := memLp_and_lpNorm_conjugated_orderedWordJet_le_totalWeight ha hR hA hr (by positivity : 0 ≤ 3*C)
      hD j 0 w.length (fun i hi => by simpa only [Nat.add_zero] using hJet i (hi.trans hj))
    have hW := weight_mono_order (hA.trans (le_max_left A 33)) hr (Nat.add_le_add_right hj w.length)
    refine ⟨h.1,h.2.trans ?_⟩
    simpa only [cap,Nat.add_zero,show (3:ℝ)*(3*C) = 9*C by ring] using
      mul_le_mul_of_nonneg_left hW (show 0 ≤ 9*C by positivity)
  have hCoord (v : List (Fin 3)) (hv : v.length ≤ 2) :
      MemLp (orderedDerivative (v.map axis) g) 2 volume ∧ lpNorm (orderedDerivative (v.map axis) g) 2 volume ≤ cap := by
    let F (y : Space) := orderedWordJet axis g y v.length
    let pr : FiniteL2Array (Fin v.length → Fin 3) E →L[ℝ] E := PiLp.proj 2 (fun _ => E) v.get
    have hEq : orderedDerivative (v.map axis) g = pr ∘ F := by
      funext y
      change orderedDerivative (v.map axis) g y = orderedDerivative (List.ofFn (axis ∘ v.get)) g y
      rw [← List.map_ofFn,List.ofFn_get]
    obtain ⟨hLp,hb⟩ := hWeighted v.length hv
    refine ⟨hEq.symm ▸ pr.comp_memLp' hLp,?_⟩
    apply (lpNorm_mono_real hLp.norm (fun y => ?_)).trans
    · rwa [lpNorm_norm hLp.aestronglyMeasurable]
    · rw [hEq]
      change ‖F y v.get‖ ≤ ‖F y‖
      exact PiLp.norm_apply_le (F y) v.get
  obtain ⟨J,hJ,hWeak⟩ := exists_smoothSpatialL2Jets hg 2 (fun v hv => (hCoord v hv).1)
  have hL2 (v : List (Fin 3)) (hv : v.length ≤ 2) : ‖J (v.map axis)‖ ≤ cap := by
    have h := hJ (v.map axis) (by simpa only [List.length_map] using hv)
    rw [Lp.norm_def,eLpNorm_congr_ae h,toReal_eLpNorm (hCoord v hv).1.aestronglyMeasurable]
    exact (hCoord v hv).2
  have hAe : ∀ᵐ y ∂(volume : Measure Space), ‖g y‖ ≤ (12*B)*cap := by
    filter_upwards [(embedding J 2 hWeak [] (by decide)).1,hJ [] (by decide)] with y hy hrep
    change J [] y = g y at hrep
    rw [← hrep]
    refine hy.trans ?_
    calc
      _ ≤ B*∑ _i : Fin 3, (cap+2*cap+cap) := mul_le_mul_of_nonneg_left
        (sum_le_sum (fun i _ => add_le_add (add_le_add (hL2 [] (by decide))
          (mul_le_mul_of_nonneg_left (hL2 [i] (by simp)) zero_le_two)) (hL2 [i,i] (by simp)))) hB.le
      _ = _ := by simp; ring
  have hBound := norm_le_of_essential_bound_of_continuous hg.continuous hAe x
  rw [show g x = χ x • D x from rfl,norm_smul,Real.norm_of_nonneg (conjugatingWeight_pos a R x).le] at hBound
  exact hBound.trans_eq (by dsimp only [cap]; rw [Nat.add_comm 2 w.length]; ring)

end ChaplyginBlowup.Acoustic
