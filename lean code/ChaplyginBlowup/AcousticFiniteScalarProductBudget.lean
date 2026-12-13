import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticFluxRemainderFromWords
import ChaplyginBlowup.SpatialL2ListSum
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! Separate the constant part of a scalar coefficient before applying
the tame time norm estimate to its actual perturbation. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 17500000 in
/-- Form the actual finite product in time L² and control each ordered
word. A high coefficient norm only multiplies the fixed-low input. -/
theorem exists_finiteScalarProduct_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 ≤ T) {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (a : Icc (0:ℝ) T → Space → ℝ),
    (∀ s, ContDiff ℝ ∞ (a s)) → HasContinuousBoundedSpatialDerivativesTo m a →
    ∀ (U : List Space → TimeL2 T (HilbertSpatialL2 ℝ)),
    HasTimeL2SpatialWeakDerivativesTo m U →
    ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
    (∀ s, let F (w : List (Fin 3)) := orderedDerivative (w.map axis) (fun x => a s x-1)
      (∀ w, w.length ≤ b → lpNorm (F w) 2 volume ≤ A₀) ∧
      ∀ w, w.length ≤ m → MemLp (F w) 2 (volume : Measure Space) ∧ lpNorm (F w) 2 volume ≤ A₁) →
    ∃ V : List Space → TimeL2 T (HilbertSpatialL2 ℝ),
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = a (projIcc 0 T hT t) x * U [] t x) ∧
      ∀ w : List (Fin 3), w.length ≤ m →
        ‖V (w.map axis)‖ ≤ ‖U (w.map axis)‖+(2:ℝ)^w.length*C*
          (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U m‖) := by
  obtain ⟨D,hD,hProd⟩ := exists_shiftedSpatialProduct_timeL2_bound (K := ℝ) (L := ℝ) (E := ℝ)
  let P := ContinuousLinearMap.mul ℝ ℝ
  let C := D*(‖P‖+1)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro T hT b m hb hbm a ha hAJ U hU A₀ A₁ hA₀ hA₁ hWords
  let I := Icc (0:ℝ) T
  let p := projIcc 0 T hT
  let a' (s : I) (x : Space) := a s x-1
  have ha' (s : I) : ContDiff ℝ ∞ (a' s) := (ha s).sub contDiff_const
  have hA' : HasContinuousBoundedSpatialDerivativesTo m a' :=
    hAJ.sub (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ)) ha (fun _ => contDiff_const)
  let K (s : I) (x : Space) := P (a' s x)
  have hK (s : I) : ContDiff ℝ ∞ (K s) := P.contDiff.comp (ha' s)
  obtain ⟨M,V,hM,hV,hV₀,hVS⟩ := exists_timeL2_spatialJets_of_finiteMultiplier_with_slices
    hT m K hK (hA'.map P ha') U hU
  choose A hA hAW hLow hHigh using fun s : I =>
    exists_smoothScalarCoefficient_weakWords_with_bounds (ha' s) hbm (hWords s).1 (hWords s).2
  refine ⟨U+V,hU.add hV,?_,?_⟩
  · filter_upwards [hV₀,Lp.coeFn_add (U []) (V [])] with t ht hSum
    change (U []+V []) t = U [] t+V [] t at hSum
    change ∀ᵐ x ∂(volume : Measure Space), (U []+V []) t x = _
    rw [hSum]
    filter_upwards [ht,Lp.coeFn_add (U [] t) (V [] t)] with x hx hAdd
    change (U [] t+V [] t) x = U [] t x+V [] t x at hAdd
    rw [hAdd,hx]
    change U [] t x + (a (p t) x-1)*U [] t x = _
    ring
  · intro w hw
    let l := w.map axis
    let F (t : ℝ) (j : List Space) := orderedDerivative j (a' (p t))
    have hLen : l.length ≤ m := by simpa only [l,List.length_map] using hw
    have hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V l t x = ((derivativePartitions w).map (fun j y =>
          P (F t ((j.1++[]).map axis) y) (U (j.2.map axis) t y))).sum x := by
      filter_upwards [hVS l hLen] with t ht
      rw [ht]
      unfold orderedJetProduct
      erw [derivativePartitions_map,List.map_map]
      apply spatialL2_coe_listSum
      intro j hj
      have hjLen := derivativePartitions_length hj
      filter_upwards [hM (j.1.map axis) (by simp only [List.length_map]; omega)
        (p t) (U (j.2.map axis) t)] with x hx
      change M (j.1.map axis) (p t) (U (j.2.map axis) t) x =
        orderedDerivative (j.1.map axis) (K (p t)) x (U (j.2.map axis) t x) at hx
      change M (j.1.map axis) (p t) (U (j.2.map axis) t) x =
        P (F t ((j.1++[]).map axis) x) (U (j.2.map axis) t x)
      rw [hx,List.append_nil]
      have he := orderedDerivative_map isOpen_univ (j.1.map axis) P (ha' (p t)).contDiffOn (mem_univ x)
      exact congrArg (fun L : ℝ →L[ℝ] ℝ => L (U (j.2.map axis) t x)) he
    have hCoef (t : ℝ) :
        (∀ j, ContDiff ℝ ∞ (F t j)) ∧
        (∀ j (i : Fin 3) x, fderiv ℝ (F t j) x (axis i) = F t (axis i::j) x) ∧
        (∀ j, j.length ≤ m → (A (p t) j : Space → ℝ) =ᵐ[volume] F t j) ∧
        HasSpatialWeakDerivativesTo m (A (p t)) ∧
        (∀ k ≤ b, spatialWordMaximum (A (p t)) k ≤ A₀) ∧
        (∀ k ≤ m, spatialWordMaximum (A (p t)) k ≤ A₁) :=
      ⟨fun j => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ j (ha' (p t)).contDiffOn),
        fun _ _ _ => rfl,hA (p t),hAW (p t),hLow (p t),hHigh (p t)⟩
    have hBound := hProd F (fun t => A (p t)) U P w [] b m m hb hbm le_rfl hw
      (by simpa using hw.trans (Nat.le_add_right m 2)) (by simpa using hw) hU
      hA₀ hA₁ (Eventually.of_forall hCoef) (V l) hRep
    refine (norm_add_le (U l) (V l)).trans (add_le_add le_rfl (hBound.trans ?_))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hD.le

end ChaplyginBlowup.Acoustic
