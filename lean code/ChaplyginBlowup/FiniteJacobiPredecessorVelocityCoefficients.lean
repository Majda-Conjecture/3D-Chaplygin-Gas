import ChaplyginBlowup.FiniteClampedSpatialCoefficient
import ChaplyginBlowup.MeasurableTimeSpatialWords

/-! The complex coefficient of the same background velocity in the
Bessel source calculation. At predecessor order n its higher spatial
bounds use only the given derivatives through n+2. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 22000000 in
theorem exists_finite_predecessorVelocityCoefficients_of_closedSlices (b a : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n : ℕ}, b ≤ n →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ t : Icc 0 T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc 0 T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => G l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a →
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (projIcc 0 T hT.le t,x) i : ℂ)
    (∀ᵐ t ∂timeMeasure T, ∀ i x, V t i x = (v (t,x) i : ℂ)) ∧
    (∀ t i, ContDiff ℝ ∞ (V t i)) ∧
    ∃ (Kcap : Fin 3 → ℕ → ℝ) (A : Fin 3 → ℝ → List Space → Sobolev.SpatialL2),
      (∀ t i k, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k (V t i) x‖ ≤ Kcap i k) ∧
      (∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (V z.1 i) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      (∀ i l, l.length ≤ n → MemLp (fun z : SpaceTime => orderedDerivative l (V z.1 i) z.2)
        ⊤ ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∀ i, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n+2 → (A i t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (V t i)) ∧
        HasSpatialWeakDerivativesTo (n+2) (A i t) ∧
        (∀ j ≤ b+2, spatialWordMaximum (A i t) j ≤ P^d) ∧
        ∀ j ≤ n+2, spatialWordMaximum (A i t) j ≤
          P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1) := by
  let L (i : Fin 3) : AcousticFibre →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ ℝ Space))
  let C := 1+∑ i : Fin 3, ‖L i‖
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  let d := a+k+2
  refine ⟨d,?_⟩
  intro T P hT hP n hbn c v hvC hc hv G Γ E hG hG₀ B hLow V
  let I := Icc (0:ℝ) T
  let F (z : SpaceTime) := energyPairMap (c z-1,v z)
  let f (t : I) (x : Space) := F (t,x)
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  let w (i : Fin 3) (z : SpaceTime) := L i (F z)
  have hSmooth (t : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (V t i) :=
    (L i).contDiff.comp (hf (projIcc 0 T hT.le t))
  have hMeas (i : Fin 3) (l : List Space) :
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (V z.1 i) z.2)
        ((timeMeasure T).prod (volume : Measure Space)) := by
    let P : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
    have hCont : ContinuousOn (P ∘ v) (Ioo 0 T ×ˢ (univ : Set Space)) :=
      P.continuous.comp_continuousOn (hvC.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    refine (aestronglyMeasurable_spatialWord_on_timeCylinder hCont
      (fun t ht => P.contDiff.comp (hv ⟨t,Ioo_subset_Icc_self ht⟩)) l).congr ?_
    rw [← slabVolume_eq_prod T]
    have hInside : ∀ᵐ z : SpaceTime ∂slabVolume T, z ∈ Ioo 0 T ×ˢ (univ : Set Space) :=
      ae_restrict_mem (μ := (volume : Measure SpaceTime))
        (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Space)))
    filter_upwards [hInside] with z hz
    have hSlice : V z.1 i = fun x => P (v (z.1,x)) := by
      funext x
      change (v (projIcc 0 T hT.le z.1,x) i : ℂ) = _
      rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hz.1)]
      rfl
    rw [hSlice] <;> rfl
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
  have hData (i : Fin 3) (t : I) (j : ℕ) (hj : j ≤ n+2)
      (l : List (Fin 3)) (hl : l.length ≤ j) :
      let F' := orderedDerivative (l.map axis) (fun x : Space => w i (t,x))
      MemLp F' 2 (volume : Measure Space) ∧
      lpNorm F' 2 volume ≤ (3:ℝ)^j*(‖L i‖*‖spatialSobolevTraceSize G j‖) := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hl (L i) G f hf (fun t l e hlen => hG t l e (lt_of_lt_of_le hlen hj)) hG₀ t
    have ho := orderedCoordinate_norm_le_iterated ((L i).contDiff.comp (hf t)) l h.1
    exact ⟨ho.1,ho.2.trans (h.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hl) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))⟩
  let H := P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1)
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
      (fun l hl => (hData i t (n+2) le_rfl l hl).1)
      (fun l hl => (hData i t (b+2) (by omega) l hl).2.trans (h₀ i))
      (fun l hl => (hData i t (n+2) le_rfl l hl).2.trans (h₁ i))
  choose A hA using hJets
  let J (i : Fin 3) (t : ℝ) := A i (projIcc 0 T hT.le t)
  have hH : 0 ≤ H := mul_nonneg (by positivity) hB
  obtain ⟨cap,hCap₀,hCap⟩ := show ∃ cap : Fin 3 → List Space → ℝ,
      (∀ i l, 0 ≤ cap i l) ∧
      ∀ i l, l.length+2 ≤ n+2 → ∀ t x, ‖orderedDerivative l (V t i) x‖ ≤ cap i l from by
    have h (i : Fin 3) := exists_finite_spatialCoefficient_word_caps (n+2)
      (fun t => V t i) (J i) (fun t => hSmooth t i)
      (fun t => (hA i (projIcc 0 T hT.le t)).2.1)
      (fun t => (hA i (projIcc 0 T hT.le t)).1) hH
      (fun t => (hA i (projIcc 0 T hT.le t)).2.2.2)
    choose cap hcap₀ hcap using h
    exact ⟨cap,hcap₀,hcap⟩
  let Kcap (i : Fin 3) (k : ℕ) := ∑ w : Fin k → Fin 3, cap i ((List.ofFn w).map axis)
  refine ⟨?_,hSmooth,Kcap,J,?_,hMeas,?_,?_⟩
  · filter_upwards [ae_timeInterior T] with t ht
    intro i x
    dsimp only [V]
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]
  · intro t i k hk x
    exact (norm_iteratedFDeriv_le_sum_coordinateWord k (hSmooth t i) x).trans
      (Finset.sum_le_sum fun w _ => hCap i ((List.ofFn w).map axis)
        (by simpa only [List.length_map,List.length_ofFn] using (Nat.add_le_add_right hk 2)) t x)
  · intro i l hl
    exact memLp_top_of_bound (hMeas i l) (cap i l)
      (Eventually.of_forall fun z => hCap i l (Nat.add_le_add_right hl 2) z.1 z.2)
  · intro i
    exact Eventually.of_forall fun t => hA i (projIcc 0 T hT.le t)

set_option maxHeartbeats 22000000 in
theorem exists_finite_predecessorVelocityCoefficients_of_background (b a : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n : ℕ}, b ≤ n →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => G l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a →
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (projIcc 0 T hT.le t,x) i : ℂ)
    (∀ᵐ t ∂timeMeasure T, ∀ i x, V t i x = (v (t,x) i : ℂ)) ∧
    (∀ t i, ContDiff ℝ ∞ (V t i)) ∧
    ∃ (Kcap : Fin 3 → ℕ → ℝ) (A : Fin 3 → ℝ → List Space → Sobolev.SpatialL2),
      (∀ t i k, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k (V t i) x‖ ≤ Kcap i k) ∧
      (∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (V z.1 i) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      (∀ i l, l.length ≤ n → MemLp (fun z : SpaceTime => orderedDerivative l (V z.1 i) z.2)
        ⊤ ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∀ i, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n+2 → (A i t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (V t i)) ∧
        HasSpatialWeakDerivativesTo (n+2) (A i t) ∧
        (∀ j ≤ b+2, spatialWordMaximum (A i t) j ≤ P^d) ∧
        ∀ j ≤ n+2, spatialWordMaximum (A i t) j ≤
          P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1) := by
  obtain ⟨d,h⟩ := exists_finite_predecessorVelocityCoefficients_of_closedSlices b a
  refine ⟨d,?_⟩
  intro T P hT hP n hbn O hO hSlab c v hc hv
  have hSlice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : SpaceTime → F) (hf : ContDiffOn ℝ ∞ f O) (t : Icc (0:ℝ) T) :
      ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  exact h hT hP hbn c v (hv.continuousOn.mono hSlab) (hSlice c hc) (hSlice v hv)

end ChaplyginBlowup.Acoustic
