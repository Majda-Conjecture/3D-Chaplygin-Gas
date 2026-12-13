import ChaplyginBlowup.JacobiMaterialFlowTrace
import ChaplyginBlowup.CorrectedTransportPhysicalNorm
import ChaplyginBlowup.WeakSobolevTameProduct

/-! Take the mass-weighted Hilbert trace after differentiating the same
corrected velocity. Every occurrence of a high velocity coefficient
in the right hand side multiplies a fixed low norm of z. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

set_option maxHeartbeats 600000 in
private theorem lpNorm_halfResidual_smul {T K : ℝ} {ρ γ : SpaceTime → ℝ} {z : SpaceTime → Space}
    (hK : 0 ≤ K) (hγ : MemLp (fun y => γ y/2) ⊤ (slabMassMeasure T ρ))
    (hSup : ∀ᵐ y ∂slabMassMeasure T ρ, |γ y/2| ≤ K) (hz : MemLp z 2 (slabMassMeasure T ρ)) :
    lpNorm (fun y => (γ y/2) • z y) 2 (slabMassMeasure T ρ) ≤ K*lpNorm z 2 (slabMassMeasure T ρ) := by
  letI : ENNReal.HolderTriple ⊤ (2 : ℝ≥0∞) 2 := ⟨by simp⟩
  let a : SpaceTime → ℝ := fun y => γ y/2
  have hm : MemLp (a • z) 2 (slabMassMeasure T ρ) :=
    MemLp.smul (p := ⊤) (q := 2) (r := 2) (φ := a) (f := z) hz hγ
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun y => (γ y/2) • z y) (g := z)
    (hSup.mono fun y hy => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) 2
  change lpNorm (a • z) 2 (slabMassMeasure T ρ) ≤ K*lpNorm z 2 (slabMassMeasure T ρ)
  change eLpNorm (a • z) 2 (slabMassMeasure T ρ) ≤ ENNReal.ofReal K*eLpNorm z 2 (slabMassMeasure T ρ) at h
  rw [← toReal_eLpNorm (p := 2) hm.1,← toReal_eLpNorm (p := 2) hz.1]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] using h'

/-- The low H² bound gives a uniform bound for the actual half-density
coefficient in the flow derivative. -/
theorem exists_halfResidual_slab_sup_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {γ ρ : SpaceTime → ℝ}
      (G : List Space → Trace T (HilbertSpatialL2 ℝ)) (b : ℕ), 2 ≤ b →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
      (∀ t, HasSpatialWeakDerivativesTo b (fun l => G l t)) →
      (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
      ∀ᵐ y ∂slabMassMeasure T ρ, |γ y/2| ≤ C*‖spatialSobolevTraceSize G b‖ := by
  obtain ⟨C,hC,hEst⟩ := exists_smoothHilbert_wordSupBound (K := ℝ)
  refine ⟨12*C,by positivity,?_⟩
  intro T γ ρ G b hb hγ hG hG₀
  apply (withDensity_absolutelyContinuous (slabVolume T) _).ae_le
  filter_upwards [ae_restrict_mem (slabInterior T).isOpen.measurableSet] with y hy
  let t : Icc (0:ℝ) T := ⟨y.1,Ioo_subset_Icc_self hy.1⟩
  let a (l : List Space) := orderedDerivative l (fun x : Space => γ (t,x))
  have hRep (l : List Space) (hl : l.length ≤ b) : (G l t : Space → ℝ) =ᵐ[volume] a l := by
    induction l with
    | nil => exact hG₀ t
    | cons d l ih =>
      have hl' : l.length < b := Nat.lt_of_succ_le hl
      exact (hG t l d hl').ae_eq_fderiv_of_contDiff
        (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hγ t).contDiffOn)) (ih hl'.le)
  have h := hEst a (fun l => G l t) b
    (fun l => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hγ t).contDiffOn))
    (fun _ _ _ => rfl) hRep [] hb y.2
  let N := ‖spatialSobolevTraceSize G b‖
  have hW (l : List (Fin 3)) (hl : l.length ≤ b) : ‖G (l.map axis) t‖ ≤ N :=
    ((G _).norm_coe_le_norm t).trans (by simpa only [N,List.ofFn_get] using
      norm_coordinate_traceWord_le_sobolevTraceSize G hl l.get)
  have hS : (∑ i : Fin 3, (‖G [] t‖+2*‖G [axis i] t‖+‖G [axis i,axis i] t‖)) ≤ 12*N := by
    calc
      _ ≤ ∑ _i : Fin 3, (N+2*N+N) := Finset.sum_le_sum fun i _ => add_le_add
        (add_le_add (hW [] (Nat.zero_le _)) (mul_le_mul_of_nonneg_left (hW [i] (by simp; omega)) (by norm_num)))
        (hW [i,i] (by simpa using hb))
      _ = _ := by simp; ring
  change |γ y/2| ≤ 12*C*N
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h' : |γ y| ≤ C*(12*N) := h.trans (mul_le_mul_of_nonneg_left hS hC.le)
  linarith [abs_nonneg (γ y)]

set_option maxHeartbeats 4300000 in
theorem exists_correctedFlowTrace_physical_size_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ {T c₀ c₁ : ℝ} (hT : 0 < T), 0 < c₀ → 0 ≤ c₁ →
    ∀ {n b : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (v : SpaceTime → Space) (c ρ γ : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let μ := slabMassMeasure T ρ
    (∀ᵐ y ∂slabVolume T, c₀ ≤ ρ y ∧ ρ y ≤ c₁) →
    ContDiffOn ℝ ∞ v (slabInterior T) → (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => U l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    (∀ t, HasSpatialWeakDerivativesTo b (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) → MemLp (fun y => γ y/2) ⊤ μ →
    ∀ (z F : List Space → SpaceTime → Space) (Z J : List Space → spaceFirstL2 T)
      (W : List Space → Trace T SpatialL2),
    let V (l : List Space) := (slabSpatialSlices T).symm (Z l)
    let H (l : List Space) := (slabSpatialSlices T).symm (J l)
    HasTimeL2SpatialWeakDerivativesTo n V →
    (∀ l : List Space, l.length ≤ n → MemLp (z l) 2 μ ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), V l t x = z l (t,x)) →
    (∀ l : List Space, l.length ≤ n → MemLp (F l) 2 μ ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), H l t x = F l (t,x)) →
    (∀ l : List Space, l.length ≤ n → ‖W l‖ ≤ (Real.sqrt c₀)⁻¹*
        (lpNorm (z l) 2 μ / Real.sqrt T +Real.sqrt T*
          lpNorm (fun y => correctedTransportWord v z F l y+(γ y/2) • z l y) 2 μ)) →
    let u := labelTimeSobolevNorm Z n
    let u₀ := labelTimeSobolevNorm Z b
    let f := labelTimeSobolevNorm J n
    let Hc := ‖spatialSobolevTraceSize U n‖*((3:ℝ)^(b+1)*u₀)+
      (1+‖spatialSobolevTraceSize U b‖)*((3:ℝ)^(n+1)*u)
    ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^n*(Real.sqrt c₀)⁻¹*
      (Real.sqrt c₁*u/Real.sqrt T + Real.sqrt T*(Real.sqrt c₁*f+
        3*(Real.sqrt c₁*((2:ℝ)^n*D)*Hc)+D*‖spatialSobolevTraceSize G b‖*(Real.sqrt c₁*u))) := by
  obtain ⟨D₀,hD₀,hParts⟩ := exists_correctedTransportPart_physical_bound
  obtain ⟨D₁,hD₁,hSup⟩ := exists_halfResidual_slab_sup_bound
  let D := max D₀ D₁
  have hD := hD₀.trans_le (le_max_left D₀ D₁)
  refine ⟨D,hD,?_⟩
  intro T c₀ c₁ hT h₀ h₁ n b hb hbn v c ρ γ I μ hρ hv hvS hcS U G hU hU₀ hγS hG hG₀ hγ z F Z J W V H hV hz hF hW u u₀ f Hc
  have hΓ := hSup (γ := γ) (ρ := ρ) G b (by omega) hγS hG hG₀
  let K := D*‖spatialSobolevTraceSize G b‖
  have hK : 0 ≤ K := mul_nonneg hD.le (norm_nonneg _)
  have hΓ' := hΓ.mono fun y hy => hy.trans (mul_le_mul_of_nonneg_right (le_max_right D₀ D₁) (norm_nonneg _))
  have hCmp := slabVolume_le_massMeasure h₀ (hρ.mono fun _ hy => hy.1)
  have hSqrt := Real.sqrt_nonneg c₁
  have hu : 0 ≤ u := labelTimeSobolevNorm_nonneg _ _
  have hu₀ : 0 ≤ u₀ := labelTimeSobolevNorm_nonneg _ _
  have hf : 0 ≤ f := labelTimeSobolevNorm_nonneg _ _
  have hHc : 0 ≤ Hc := by dsimp only [Hc]; positivity
  have hMass (r : List Space → SpaceTime → Space) (R : List Space → spaceFirstL2 T)
      (hr : ∀ l : List Space, l.length ≤ n → MemLp (r l) 2 μ ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (R l) t x = r l (t,x))
      (w : List (Fin 3)) (hw : w.length ≤ n) :
      lpNorm (r (w.map axis)) 2 μ ≤ Real.sqrt c₁*labelTimeSobolevNorm R n := by
    obtain ⟨hm,hrep⟩ := hr (w.map axis) (by simpa only [List.length_map] using hw)
    have hp : MemLp (r (w.map axis)) 2 ((timeMeasure T).prod (volume : Measure Space)) := by
      rw [← slabVolume_eq_prod]
      exact (hm.smul_measure ENNReal.ofReal_ne_top).mono_measure hCmp
    refine (lpNorm_slabMass_le_of_time_representative h₁ (hρ.mono fun _ h => h.2) _ hp _ hrep).trans
      (mul_le_mul_of_nonneg_left ?_ hSqrt)
    rw [LinearIsometryEquiv.norm_map]
    simpa only [List.ofFn_get] using (norm_weakWord_le_maximum R w.get).trans (spatialWordMaximum_le_labelTimeSobolevNorm R hw)
  let M := Real.sqrt c₁*((2:ℝ)^n*D)*Hc
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let cap := (Real.sqrt c₀)⁻¹*(Real.sqrt c₁*u/Real.sqrt T+
    Real.sqrt T*(Real.sqrt c₁*f+3*M+K*(Real.sqrt c₁*u)))
  have hcap : 0 ≤ cap := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (add_nonneg (div_nonneg (mul_nonneg hSqrt hu) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
        (add_nonneg (mul_nonneg hSqrt hf) (mul_nonneg (by norm_num) hM))
        (mul_nonneg hK (mul_nonneg hSqrt hu)))))
  rw [mul_assoc ((2:ℝ)^n) (Real.sqrt c₀)⁻¹]
  change ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^n*cap
  apply spatialSobolevTraceSize_le_of_wordBounds (E := Space) n W hcap
  intro j hj i
  let w := List.ofFn i
  let l := w.map axis
  have hw : w.length ≤ n := by simpa only [w,List.length_ofFn] using hj
  have hl : l.length ≤ n := by simpa only [l,List.length_map] using hw
  have hPart (k : Fin 3) : MemLp (correctedTransportPart v z k l) 2 μ ∧
      lpNorm (correctedTransportPart v z k l) 2 μ ≤ M := by
    obtain ⟨hm,hp⟩ := hParts hT h₀ h₁ hb hbn v c ρ hρ hv hvS hcS U hU hU₀ z Z hV hz k w hw
    exact ⟨hm,hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw) (le_max_left D₀ D₁) hD₀.le (by positivity)) hSqrt) hHc)⟩
  have hSum : lpNorm (∑ k : Fin 3, correctedTransportPart v z k l) 2 μ ≤ 3*M := by
    refine (lpNorm_sum_le (fun k _ => (hPart k).1) (by norm_num)).trans ?_
    exact (Finset.sum_le_sum (fun k _ => (hPart k).2)).trans_eq (by simp [nsmul_eq_mul])
  let C := correctedTransportWord v z F l
  have hCh : MemLp C 2 μ := by
    dsimp only [C]
    rw [correctedTransportWord_eq]
    exact (hF l hl).1.sub (memLp_finsetSum' _ fun k _ => (hPart k).1)
  have hCnorm : lpNorm C 2 μ ≤ Real.sqrt c₁*f+3*M := by
    dsimp only [C]
    rw [correctedTransportWord_eq]
    exact (lpNorm_sub_le (hF l hl).1 (by norm_num)).trans (add_le_add (hMass F J hF w hw) hSum)
  have hzn := hMass z Z hz w hw
  have hHalf := (lpNorm_halfResidual_smul (K := K) hK hγ hΓ' (hz l hl).1).trans
    (mul_le_mul_of_nonneg_left hzn hK)
  have hTot := (lpNorm_add_le (g := fun y => (γ y/2) • z l y) hCh (by norm_num)).trans (add_le_add hCnorm hHalf)
  exact (hW l hl).trans (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right hzn (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left hTot (Real.sqrt_nonneg _))) (by positivity))

end ChaplyginBlowup.Acoustic
