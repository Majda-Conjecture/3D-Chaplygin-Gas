import ChaplyginBlowup.AcousticBesselInputTimeBounds
import ChaplyginBlowup.AcousticBesselProductTime
import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.PhysicalMassProjection

/-! The velocity coefficients in the regular Jacobi source come from the
same background. Clamp time only to define representatives outside the
physical slab, so the estimates use the given background Sobolev norms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 13000000 in
theorem clampedSpatialCoefficient_timeData {T : ℝ} (hT : 0 < T)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {f : SpaceTime → ℂ} (hf : ContDiffOn ℝ ∞ f O)
    (s : List Space → ℝ)
    (hs : ∀ (t : Icc (0:ℝ) T) l x, ‖orderedDerivative l (fun y : Space => f (t,y)) x‖ ≤ s l) :
    let V (t : ℝ) (x : Space) := f (projIcc 0 T hT.le t,x)
    (∀ t, ContDiff ℝ ∞ (V t)) ∧
    (∀ t n, boundedSobolevCoefficient n (V t)) ∧
    (∀ I : List (Fin 3), ∀ t l x,
      ‖orderedDerivative l (spatialCoefficientJet I (V t)) x‖ ≤ s (l++I.reverse.map axis)) ∧
    ∀ (I : List (Fin 3)) (l : List Space), AEStronglyMeasurable
      (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet I (V z.1)) z.2)
      ((timeMeasure T).prod (volume : Measure Space)) := by
  intro V
  let I := Icc (0:ℝ) T
  let S := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hSub : S ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hV (t : ℝ) : ContDiff ℝ ∞ (V t) := by
    let r := projIcc 0 T hT.le t
    exact contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨r.property,mem_univ x⟩))
  have hWord (t : ℝ) (l : List Space) (x : Space) : ‖orderedDerivative l (V t) x‖ ≤ s l :=
    hs (projIcc 0 T hT.le t) l x
  refine ⟨hV,?_,?_,?_⟩
  · intro t n
    apply boundedSobolevCoefficient_of_uniform_derivatives (hV t) _ n
    intro k
    refine ⟨∑ w : Fin k → Fin 3, s ((List.ofFn w).map axis),fun x => ?_⟩
    exact (norm_iteratedFDeriv_le_sum_coordinateWord k (hV t) x).trans
      (Finset.sum_le_sum fun w _ => hWord t ((List.ofFn w).map axis) x)
  · intro j t l x
    rw [spatialCoefficientJet_eq_reverse_ordered,← orderedDerivative_append_eq]
    exact hWord t (l++j.reverse.map axis) x
  · intro j l
    let w := l++j.reverse.map axis
    let W := w.map fun e => ((0,e) : SpaceTime)
    rw [← slabVolume_eq_prod T]
    have hMeas : AEStronglyMeasurable (orderedDerivative W f) (slabVolume T) :=
      (orderedDerivative_contDiffOn hO W hf).continuousOn.mono hSub
        |>.aestronglyMeasurable hS.measurableSet
    refine hMeas.congr ((ae_restrict_mem hS.measurableSet).mono fun z hz => ?_)
    have hEq : V z.1 = fun y : Space => f (z.1,y) := by
      funext x
      exact congrArg (fun r : ℝ => f (r,x)) (by
        change ((projIcc 0 T hT.le z.1 : I) : ℝ) = z.1
        rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hz.1)])
    change orderedDerivative W f z = orderedDerivative l (spatialCoefficientJet j (V z.1)) z.2
    rw [spatialCoefficientJet_eq_reverse_ordered,← orderedDerivative_append_eq,hEq]
    have hSlice := orderedDerivativeWithin_spaceSlice isOpen_Ioo.uniqueDiffOn
      (hf.mono hSub) hz.1 w z.2
    change orderedDerivativeWithin S W f z = orderedDerivative w (fun y => f (z.1,y)) z.2 at hSlice
    rwa [orderedDerivativeWithin_eqOn_open hS (Subset.rfl) W f hz] at hSlice

set_option maxHeartbeats 22000000 in
theorem exists_predecessorVelocityCoefficients_of_background (b a : ℕ) (orderPower : ℕ := 4) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n : ℕ}, b ≤ n →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ j t, HasSpatialWeakDerivativesTo j (fun l => G l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a →
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (projIcc 0 T hT.le t,x) i : ℂ)
    (∀ᵐ t ∂timeMeasure T, ∀ i x, V t i x = (v (t,x) i : ℂ)) ∧
    (∀ t i, ContDiff ℝ ∞ (V t i) ∧ boundedSobolevCoefficient 3 (V t i)) ∧
    ∃ (s : List (Fin 3) → Fin 3 → List Space → ℝ)
      (A : Fin 3 → ℝ → List Space → Sobolev.SpatialL2),
      (∀ I i t l x, ‖orderedDerivative l (spatialCoefficientJet I (V t i)) x‖ ≤ s I i l) ∧
      (∀ I i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet I (V z.1 i)) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∀ i, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n+2 → (A i t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (V t i)) ∧
        HasSpatialWeakDerivativesTo (n+2) (A i t) ∧
        (∀ j ≤ b+2, spatialWordMaximum (A i t) j ≤ P^d) ∧
        ∀ j ≤ n+2, spatialWordMaximum (A i t) j ≤
          P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^orderPower)*B (n+1) := by
  let L (i : Fin 3) : AcousticFibre →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ ℝ Space))
  let C := 1+∑ i : Fin 3, ‖L i‖
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  let d := a+k+2
  refine ⟨d,?_⟩
  intro T P hT hP n hbn O hO hSlab c v hc hv G Γ E hG hG₀ B hLow V
  let I := Icc (0:ℝ) T
  let F (z : SpaceTime) := energyPairMap (c z-1,v z)
  let f (t : I) (x : Space) := F (t,x)
  have hF : ContDiffOn ℝ ∞ F O :=
    energyPairMap.contDiff.comp_contDiffOn ((hc.sub contDiffOn_const).prodMk hv)
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  have hfSup (j : ℕ) : HasContinuousBoundedSpatialDerivativesTo j f :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G f hf (hG (j+2)) hG₀
  obtain ⟨s,hs,_⟩ := exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives hT.le hfSup
  let w (i : Fin 3) (z : SpaceTime) := L i (F z)
  have hw (i : Fin 3) : ContDiffOn ℝ ∞ (w i) O := (L i).contDiff.comp_contDiffOn hF
  have hws (i : Fin 3) (t : I) (l : List Space) (x : Space) :
      ‖orderedDerivative l (fun y : Space => w i (t,y)) x‖ ≤ ‖L i‖*s l := by
    change ‖orderedDerivative l (L i ∘ f t) x‖ ≤ _
    rw [orderedDerivative_map isOpen_univ l (L i) (hf t).contDiffOn (mem_univ x)]
    exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs t l x) (norm_nonneg _))
  have hTime (i : Fin 3) := clampedSpatialCoefficient_timeData hT hO hSlab (hw i)
    (fun l => ‖L i‖*s l) (hws i)
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hLP (i : Fin 3) : ‖L i‖ ≤ P^k := by
    refine (Finset.single_le_sum (fun j _ => norm_nonneg (L j)) (Finset.mem_univ i)).trans ?_
    exact (le_add_of_nonneg_left zero_le_one).trans (hk.le.trans (pow_le_pow_left₀ zero_le_two hP _))
  have hG_le (j k : ℕ) (hjk : j ≤ k+2) : ‖spatialSobolevTraceSize G j‖ ≤ B k := by
    have h := norm_spatialSobolevTraceSize_monotone G hjk
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [h,norm_nonneg (spatialSobolevTraceSize Γ (k+1)),norm_nonneg (spatialSobolevTraceSize E k)]
  have hLowG : (3:ℝ)^(b+2)*‖spatialSobolevTraceSize G (b+2)‖ ≤ P^a :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (b+2))) (hG_le (b+2) (b+2) (by omega))
      (norm_nonneg _) (by positivity)).trans hLow
  have hData (i : Fin 3) (t : I) (j : ℕ) (l : List (Fin 3)) (hl : l.length ≤ j) :
      let F' := orderedDerivative (l.map axis) (fun x : Space => w i (t,x))
      MemLp F' 2 (volume : Measure Space) ∧
      lpNorm F' 2 volume ≤ (3:ℝ)^j*(‖L i‖*‖spatialSobolevTraceSize G j‖) := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hl (L i) G f hf (hG j) hG₀ t
    have ho := orderedCoordinate_norm_le_iterated ((L i).contDiff.comp (hf t)) l h.1
    exact ⟨ho.1,ho.2.trans (h.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hl) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))⟩
  let H := P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^orderPower)*B (n+1)
  have hB : 0 ≤ B (n+1) := (norm_nonneg (spatialSobolevTraceSize G (n+2))).trans
    (hG_le (n+2) (n+1) (by omega))
  have h₀ (i : Fin 3) :
      (3:ℝ)^(b+2)*(‖L i‖*‖spatialSobolevTraceSize G (b+2)‖) ≤ P^d := calc
    _ = ‖L i‖*((3:ℝ)^(b+2)*‖spatialSobolevTraceSize G (b+2)‖) := by ring
    _ ≤ P^k*P^a := mul_le_mul (hLP i) hLowG (by positivity) (pow_nonneg hP₀ _)
    _ = P^(k+a) := (pow_add P k a).symm
    _ ≤ P^d := pow_le_pow_right₀ hP₁ (by dsimp only [d]; omega)
  have h₁ (i : Fin 3) :
      (3:ℝ)^(n+2)*(‖L i‖*‖spatialSobolevTraceSize G (n+2)‖) ≤ H := by
    have hThree : (3:ℝ)^(n+2) ≤ P^(2*(n+2)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num)
        ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) _
    have hPow : 2*(n+2)+k ≤ d*(n+2) := calc
      _ ≤ 2*(n+2)+k*(n+2) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right k (by omega)) _
      _ = (2+k)*(n+2) := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [d]; omega)
    calc
      _ ≤ P^(2*(n+2))*(P^k*B (n+1)) := mul_le_mul hThree
        (mul_le_mul (hLP i) (hG_le (n+2) (n+1) (by omega)) (norm_nonneg _) (pow_nonneg hP₀ _))
        (by positivity) (pow_nonneg hP₀ _)
      _ = P^(2*(n+2)+k)*B (n+1) := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ hP₁ hPow).trans
          (le_mul_of_one_le_right (pow_nonneg hP₀ _) (Real.one_le_exp (by positivity)))) hB
  have hJets (i : Fin 3) (t : I) :=
    exists_smoothCoefficient_weakWords_with_bounds ((L i).contDiff.comp (hf t)) (Nat.add_le_add_right hbn 2)
      (fun l hl => (hData i t (n+2) l hl).1)
      (fun l hl => (hData i t (b+2) l hl).2.trans (h₀ i))
      (fun l hl => (hData i t (n+2) l hl).2.trans (h₁ i))
  choose A hA using hJets
  let J (i : Fin 3) (t : ℝ) := A i (projIcc 0 T hT.le t)
  refine ⟨?_,?_,fun l i w => ‖L i‖*s (w++l.reverse.map axis),J,?_,?_,?_⟩
  · filter_upwards [ae_timeInterior T] with t ht
    intro i x
    dsimp only [V]
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]
  · intro t i
    exact ⟨(hTime i).1 t,(hTime i).2.1 t 3⟩
  · exact fun l i t w x => (hTime i).2.2.1 l t w x
  · exact fun l i w => (hTime i).2.2.2 l w
  · intro i
    exact Eventually.of_forall fun t => hA i (projIcc 0 T hT.le t)

/-- The static logarithmic weight in the regular source has uniform
spatial derivative bounds, including at order zero. -/
theorem exists_jacobiRegularLogGradient_timeData {T : ℝ} (hT : 0 < T)
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    let g (_ : ℝ) (i : Fin 3) (x : Space) := (conjugatingLogGradient a R x i : ℂ)
    (∀ t i, ContDiff ℝ ∞ (g t i) ∧ boundedSobolevCoefficient 0 (g t i)) ∧
    ∃ B : Fin 3 → List Space → ℝ,
      (∀ t i l x, ‖orderedDerivative l (g t i) x‖ ≤ B i l) ∧
      (∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (g z.1 i) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∀ i n (I : List (Fin 3)), I.length ≤ n →
        B i (I.map axis) ≤ |a| *(max 1 (R⁻¹))^(n+1)*(2:ℝ)^((n+1)^2) := by
  intro g
  let G := conjugatingLogGradient a R
  let L (i : Fin 3) : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hG : ContDiff ℝ ∞ G := conjugatingLogGradient_contDiff a hR
  have hL (i : Fin 3) : ‖L i‖ ≤ 1 := (L i).opNorm_le_bound zero_le_one fun x => by
    change ‖(x i : ℂ)‖ ≤ 1*‖x‖
    rw [Complex.norm_real,one_mul]
    exact PiLp.norm_apply_le x i
  obtain ⟨s,hs,hUnit⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  let f (i : Fin 3) (z : SpaceTime) := L i (G z.2)
  have hf (i : Fin 3) : ContDiff ℝ ∞ (f i) :=
    (L i).contDiff.comp (hG.comp contDiff_snd)
  have hBound (t : Icc (0:ℝ) T) (i : Fin 3) (l : List Space) (x : Space) :
      ‖orderedDerivative l (fun y : Space => f i (t,y)) x‖ ≤ s l := by
    change ‖orderedDerivative l (L i ∘ G) x‖ ≤ s l
    rw [orderedDerivative_map isOpen_univ l (L i) hG.contDiffOn (mem_univ x)]
    exact ((L i).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hL i)).trans (hs l x))
  have hTime (i : Fin 3) := clampedSpatialCoefficient_timeData hT isOpen_univ
    (subset_univ _) (hf i).contDiffOn s (fun t l x => hBound t i l x)
  have hRep (t : ℝ) (i : Fin 3) : (fun x : Space => f i (projIcc 0 T hT.le t,x)) = g t i := rfl
  refine ⟨fun t i => ⟨(hTime i).1 t,(hTime i).2.1 t 0⟩,
    fun _ => s, ?_, ?_, ?_⟩
  · intro t i l x
    simpa only [spatialCoefficientJet,hRep,List.reverse_nil,List.map_nil,List.append_nil] using
      (hTime i).2.2.1 [] t l x
  · intro i l
    simpa only [spatialCoefficientJet,hRep] using (hTime i).2.2.2 [] l
  · intro i n I hI
    have hDirections : ∀ e ∈ I.map axis, ‖e‖ ≤ 1 := by
      intro e he
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
      simp [axis,PiLp.norm_single]
    change s (I.map axis) ≤ _
    rw [hUnit _ hDirections,List.length_map]
    exact conjugatingLogGradient_coordinate_growth_le a hR hI

end ChaplyginBlowup.Acoustic
