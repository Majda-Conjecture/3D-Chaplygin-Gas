import ChaplyginBlowup.MassProjectionSoundSource
import ChaplyginBlowup.SlabSobolevFromSlices

/-! The outer mass projections in Dz act on time-L² sources. The estimates are first
applied at each physical time, then integrated with the fixed and the high source norms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem norm_slice_word_le {T : ℝ} (Q : List Space → Trace T SpatialL2)
    {n : ℕ} (i : List (Fin 3)) (hi : i.length ≤ n) (t : Icc (0:ℝ) T) :
    ‖Q (i.map axis) t‖ ≤ ‖spatialSobolevTraceSize Q n‖ :=
  ((Q (i.map axis)).norm_coe_le_norm t).trans (by
    simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize Q hi i.get)

private theorem fixed_slice_size {T : ℝ} {n : ℕ} (q : List Space → SpatialL2) {F : ℝ}
    (hF : 0 ≤ F) (h : ∀ k ≤ n, ∀ i : Fin k → Fin 3, ‖q ((List.ofFn i).map axis)‖ ≤ F) :
    ‖spatialSobolevTraceSize (T := T) (fun l => ContinuousMap.const _ (q l)) n‖ ≤ (2:ℝ)^n*F := by
  apply spatialSobolevTraceSize_le_of_wordBounds _ _ hF
  intro k hk i
  exact (ContinuousMap.norm_le _ hF).mpr fun _ => h k hk i

/-- The mass projection of Y is identified on almost every slice by equality of its L²
representative in the true mass measure. Both choices use the same density and source. -/
def IsPhysicalSlabProjection {T : ℝ} (ρ : SpaceTime → ℝ) (gradient : Bool)
    (X Y : TimeL2 T SpatialL2) : Prop :=
  ∀ᵐ t ∂timeMeasure T,
    let μ := massMeasure (fun x : Space => ρ (t,x))
    ∃ J : SpatialL2 →L[ℝ] Fields μ, (∀ v : SpatialL2, (J v : Space → Space) =ᵐ[μ] v) ∧
      J (Y t) = if gradient then projection μ (J (X t)) else J (X t)-projection μ (J (X t))

set_option maxHeartbeats 4500000 in
/-- Sharp fixed/high estimates for either projection of an L²-time source, including
G₀ and the products in the equation for Dz. The exponent and the high background
factor agree with the physical estimate preceding (3.74). -/
theorem exists_massProjection_slab_of_sound_background (b a₀ : ℕ) (hb : 2 ≤ b) :
    ∃ a : ℕ, ∀ {T P : ℝ}, 0 < T → 2 ≤ P → ∀ m : ℕ, b ≤ m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let ρ (y : SpaceTime) := (c y)⁻¹
    let μ (t : I) := massMeasure (fun x => ρ (t,x))
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (D : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G D
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (X : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m X →
    ∀ (Y : TimeL2 T SpatialL2) (gradient : Bool),
      IsPhysicalSlabProjection ρ gradient ((slabSpatialSlices T).symm (X [])) Y →
    ∃ V : List Space → spaceFirstL2 T, V [] = slabSpatialSlices T Y ∧
      HasSpatialWeakDerivativesTo m V ∧
      labelTimeSobolevNorm V b ≤ P^a * labelTimeSobolevNorm X b ∧
      labelTimeSobolevNorm V m ≤ P^(a*(m+1))*Real.exp (11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))*
        (labelTimeSobolevNorm X m+B m*labelTimeSobolevNorm X b) := by
  obtain ⟨a,ha⟩ := exists_massSolenoidal_trace_of_sound_background b a₀ hb
  let d := a+4*(b+1)
  refine ⟨d,?_⟩
  intro T P hT hP m hbm c γ v I ρ μ hRange U G E hU hG hU₀ hG₀ hv hc hγ B hBudget X hX Y grad hY
  have hTrace := ha hT hP m hbm c γ v hRange U G E hU hG hU₀ hG₀ hv hc hγ hBudget
  let K := P^(a*(m+1))*Real.exp (11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  have hBg : 0 ≤ B m := (show 1 ≤ B m from
    (pressureBackground_derivative_norms_of_SobolevTrace m U G E
      (fun t l s hl => hU t l s (hl.trans_le (le_max_left (m+2) (b+4))))
      (fun t l s hl => hG t l s (hl.trans_le (le_max_left (m+1) (b+3)))) hU₀ hG₀ hv hc hγ).1) |>.trans' zero_le_one
  let lo := spatialWordTimeControl X b
  let hi := spatialWordTimeControl X m
  let c₀ := P^a*(2:ℝ)^b
  let c₁ := K*(2:ℝ)^m
  have hc₀ : 0 ≤ c₀ := mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
  have hc₁ : 0 ≤ c₁ := mul_nonneg hK (by positivity)
  let L : TimeL2 T ℝ := c₀ • lo
  let H : TimeL2 T ℝ := c₁ • (hi+B m • lo)
  have hDom₀ := spatialWordTimeControl_dominates X b
  have hDom₁ := spatialWordTimeControl_dominates X m
  have hs : ∀ᵐ t ∂timeMeasure T, ∃ W : List Space → SpatialL2, W [] = Y t ∧
      HasSpatialWeakDerivativesTo m W ∧
      (∀ i : List (Fin 3), i.length ≤ b → ‖W (i.map axis)‖ ≤ L t) ∧
      (∀ i : List (Fin 3), i.length ≤ m → ‖W (i.map axis)‖ ≤ H t) := by
    filter_upwards [hY,ae_timeInterior T,ae_coordinateWord_weakDerivative_slices hX,hDom₀,hDom₁,
      Lp.coeFn_smul c₀ lo,Lp.coeFn_smul c₁ (hi + B m • lo),Lp.coeFn_add hi (B m • lo),
      Lp.coeFn_smul (B m) lo] with t ht ht₀ hDer hLo hHi hLt hHt hAdd hBt
    let t₀ : I := ⟨t,Ioo_subset_Icc_self ht₀⟩
    let raw (l : List Space) := (slabSpatialSlices T).symm (X l) t
    let q (l : List Space) := coordinateJetEvaluation l (fun i : List (Fin 3) => raw (i.map axis))
    let Q (l : List Space) : Trace T SpatialL2 := ContinuousMap.const _ (q l)
    have hq : HasSpatialWeakDerivativesTo m q :=
      fun l e hl => coordinateJetEvaluation_finiteWeakDerivative _ hDer l hl e
    have hfixed (k : ℕ) (g : ℝ) (hg : 0 ≤ g)
        (h : ∀ j ≤ k, spatialWordMaximum raw j ≤ g) :
        ‖spatialSobolevTraceSize Q k‖ ≤ (2:ℝ)^k*g := by
      apply fixed_slice_size q hg
      intro j hj i
      rw [show q ((List.ofFn i).map axis) = raw ((List.ofFn i).map axis) from coordinateJetEvaluation_map_axis _ _]
      exact (norm_weakWord_le_maximum raw i).trans (h j hj)
    have hq₀ := hfixed b (lo t) hLo.1 hLo.2
    have hq₁ := hfixed m (hi t) hHi.1 hHi.2
    obtain ⟨V,hV,hproj,_,h₀,h₁⟩ := hTrace Q (fun _ => hq)
    obtain ⟨J,hJ,hJsol⟩ := hproj t₀
    obtain ⟨J',hJ',hJY⟩ := ht
    have hSame : J' = J := by
      ext1 f
      exact Lp.ext ((hJ' f).trans (hJ f).symm)
    rw [hSame] at hJY
    have hLow (x : Space) : P⁻¹ ≤ ρ (t,x) := (inv_le_inv₀ (zero_lt_two.trans_le hP)
      ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange t₀ x).1)).mpr (hRange t₀ x).2
    obtain ⟨_,hCompare⟩ := volume_le_massMeasure (inv_pos.mpr (zero_lt_two.trans_le hP)) hLow
    have hac : (volume : Measure Space) ≪ μ t₀ := Measure.absolutelyContinuous_of_le_smul hCompare
    have hInj : Function.Injective J := by
      intro f g h
      have hr := hJ f
      rw [h] at hr
      exact Lp.ext (hac.ae_le (hr.symm.trans (hJ g)))
    let W (l : List Space) := if grad then Q l-V l else V l
    have hw : HasSpatialWeakDerivativesTo m (fun l => W l t₀) := by
      cases grad with
      | false => exact hV t₀
      | true => exact fun l e hl => (hq l e hl).sub (hV t₀ l e hl)
    have hw0 : W [] t₀ = Y t := by
      apply hInj
      have hqnil : Q [] t₀ = raw [] := rfl
      change J (Y t) = (if grad then projection (μ t₀) (J (raw []))
        else J (raw []) - projection (μ t₀) (J (raw []))) at hJY
      rw [← hqnil] at hJY
      cases grad with
      | false => exact hJsol.trans hJY.symm
      | true =>
        change J (Q [] t₀-V [] t₀) = _
        rw [map_sub,hJsol,sub_sub_cancel]
        exact hJY.symm
    have hBounds (k : ℕ) : ‖spatialSobolevTraceSize W k‖ ≤
        max ‖spatialSobolevTraceSize V k‖ ‖spatialSobolevTraceSize (fun l => Q l-V l) k‖ := by
      cases grad with
      | false => exact le_max_left _ _
      | true => exact le_max_right _ _
    have hLo' := (hBounds b).trans (h₀.trans (mul_le_mul_of_nonneg_left hq₀ (pow_nonneg (by linarith) _)))
    have hHi' := (hBounds m).trans (h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add hq₁ (mul_le_mul_of_nonneg_left hq₀ hBg)) hK))
    refine ⟨(fun l => W l t₀),hw0,hw,?_,?_⟩
    · intro i hl
      change L t = c₀*lo t at hLt
      exact (norm_slice_word_le W i hl t₀).trans (hLo'.trans_eq (by rw [hLt]; dsimp only [c₀]; ring))
    · intro i hl
      change H t = c₁*(hi + B m • lo) t at hHt
      change (hi+B m • lo) t = hi t+(B m • lo) t at hAdd
      change (B m • lo) t = B m*lo t at hBt
      rw [hHt,hAdd,hBt]
      refine (norm_slice_word_le W i hl t₀).trans (hHi'.trans ?_)
      have hPow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hbm
      calc
        _ ≤ K*((2:ℝ)^m*hi t+B m*((2:ℝ)^m*lo t)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow hLo.1) hBg)) hK
        _ = _ := by dsimp only [c₁]; ring
  obtain ⟨V,hV₀,hV,hl,hh⟩ := exists_slabSobolev_of_slice_word_estimates hbm Y L H hs
  refine ⟨V,hV₀,hV,?_,?_⟩
  · have hRaw := norm_spatialWordTimeControl_le_of_wordMaximum X b (labelTimeSobolevNorm_nonneg X b)
      (fun _ hk => spatialWordMaximum_le_labelTimeSobolevNorm X hk)
    have hConst : (2:ℝ)^b*c₀*(3:ℝ)^(b+1) ≤ P^d := by
      have hP₁ := one_le_two.trans hP
      have h2 := pow_le_pow_left₀ zero_le_two hP b
      have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
        ((by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) (b+1)
      calc
        _ ≤ P^b*(P^a*P^b)*(P^2)^(b+1) := mul_le_mul
          (mul_le_mul h2 (mul_le_mul_of_nonneg_left h2 (by positivity)) hc₀ (by positivity))
          h3 (by positivity) (by positivity)
        _ = P^(a+2*b+2*(b+1)) := by rw [← pow_mul]; simp only [← pow_add]; congr 1 <;> omega
        _ ≤ P^d := pow_le_pow_right₀ hP₁ (by dsimp only [d]; omega)
    change labelTimeSobolevNorm V b ≤ (2:ℝ)^b*‖c₀ • lo‖ at hl
    rw [norm_smul,Real.norm_of_nonneg hc₀] at hl
    apply hl.trans
    calc
      _ ≤ (2:ℝ)^b*(c₀*((3:ℝ)^(b+1)*labelTimeSobolevNorm X b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRaw hc₀) (by positivity)
      _ = ((2:ℝ)^b*c₀*(3:ℝ)^(b+1))*labelTimeSobolevNorm X b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hConst (labelTimeSobolevNorm_nonneg _ _)
  · let N := labelTimeSobolevNorm X m+B m*labelTimeSobolevNorm X b
    have hN : 0 ≤ N := add_nonneg (labelTimeSobolevNorm_nonneg _ _)
      (mul_nonneg hBg (labelTimeSobolevNorm_nonneg _ _))
    have hRaw (k : ℕ) := norm_spatialWordTimeControl_le_of_wordMaximum X k
      (labelTimeSobolevNorm_nonneg X k) (fun _ hk => spatialWordMaximum_le_labelTimeSobolevNorm X hk)
    have hLo : ‖lo‖ ≤ (3:ℝ)^(m+1)*labelTimeSobolevNorm X b := (hRaw b).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hbm))
        (labelTimeSobolevNorm_nonneg _ _))
    have hR : ‖hi+B m • lo‖ ≤ (3:ℝ)^(m+1)*N := calc
      _ ≤ ‖hi‖+‖B m • lo‖ := norm_add_le _ _
      _ = ‖hi‖+B m*‖lo‖ := by rw [norm_smul,Real.norm_of_nonneg hBg]
      _ ≤ (3:ℝ)^(m+1)*labelTimeSobolevNorm X m+B m*((3:ℝ)^(m+1)*labelTimeSobolevNorm X b) :=
        add_le_add (hRaw m) (mul_le_mul_of_nonneg_left hLo hBg)
      _ = _ := by dsimp only [N]; ring
    let Z := Real.exp (11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))
    have h2m : (2:ℝ)^m ≤ P^(m+1) := (pow_le_pow_left₀ zero_le_two hP _).trans
      (pow_le_pow_right₀ (one_le_two.trans hP) (Nat.le_succ m))
    have h3m : (3:ℝ)^(m+1) ≤ P^(2*(m+1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ 2^2).trans
        (pow_le_pow_left₀ zero_le_two hP 2)) _
    have hConst : (2:ℝ)^m*c₁*(3:ℝ)^(m+1) ≤ P^(d*(m+1))*Z := calc
      _ ≤ P^(m+1)*(K*P^(m+1))*P^(2*(m+1)) := mul_le_mul
        (mul_le_mul h2m (mul_le_mul_of_nonneg_left h2m hK) hc₁ (by positivity))
        h3m (by positivity) (by positivity)
      _ = P^((a+4)*(m+1))*Z := by
        change P^(m+1)*(P^(a*(m+1))*Z*P^(m+1))*P^(2*(m+1)) = _
        rw [show (a+4)*(m+1) = (m+1)+a*(m+1)+(m+1)+2*(m+1) by ring,pow_add,pow_add,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans hP)
        (Nat.mul_le_mul_right _ (by dsimp only [d]; omega))) (Real.exp_pos _).le
    change labelTimeSobolevNorm V m ≤ (2:ℝ)^m*‖c₁ • (hi+B m • lo)‖ at hh
    rw [norm_smul,Real.norm_of_nonneg hc₁] at hh
    apply hh.trans
    calc
      _ ≤ (2:ℝ)^m*(c₁*((3:ℝ)^(m+1)*N)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hc₁) (by positivity)
      _ = ((2:ℝ)^m*c₁*(3:ℝ)^(m+1))*N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hConst hN

end ChaplyginBlowup.Acoustic
