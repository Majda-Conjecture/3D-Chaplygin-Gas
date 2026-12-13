import ChaplyginBlowup.PreparedPacketExactWithFlowClasses
import ChaplyginBlowup.SobolevCoordinateRepresentativeIdentity

/-! Read the pointwise decay and every ordinary spatial Sobolev member
of the same exact child from its weighted zeroth time grade. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

set_option maxRecDepth 11000 in
set_option maxHeartbeats 18500000 in
theorem ExactPacketWeightedFlowClass.physical_slices
    {T a R G Cflow : ℝ} {Φ : ℝ → Space ≃ₜ Space} {v : SpaceTime → Space}
    {u : Icc (0:ℝ) T → Space → AcousticFibre} (ha : 0 ≤ a)
    (smooth : ∀ t, ContDiff ℝ ∞ (u t))
    (flow : ExactPacketWeightedFlowClass a R G Cflow Φ v u) :
    (∃ M : ℝ, ∀ t x, conjugatingWeight a R x*(‖(u t x).snd‖+‖(u t x).fst‖) ≤ M) ∧
    ∀ (t : Icc (0:ℝ) T) (l : List (Fin 3)),
      MemLp (orderedDerivative (l.map axis) (fun x => (u t x).snd)) 2 volume ∧
      MemLp (orderedDerivative (l.map axis) (fun x => (u t x).fst)) 2 volume := by
  obtain ⟨ζ,H,A,_,_,_,same,_,state,_,_⟩ := flow
  let χ := conjugatingWeight a R
  let μ := densityMeasure fun x => (χ x)^2
  have weightOne (x : Space) : 1 ≤ χ x := by
    unfold χ conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      (div_nonneg ha (by norm_num))
  have hMeasure : (volume : Measure Space) ≤ μ := calc
    volume = (volume : Measure Space).withDensity 1 := withDensity_one.symm
    _ ≤ μ := withDensity_mono (Filter.Eventually.of_forall fun x : Space => by
      change (1:ℝ≥0∞) ≤ ENNReal.ofReal ((χ x)^2)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_pow₀ (n := 2) (weightOne x)))
  have read (t : Icc (0:ℝ) T) : ζ 0 t = u t := funext (same t)
  constructor
  · refine ⟨2*H,?_⟩
    intro t x
    have hBound := (state 0 t).2.2 0 x
    rw [read t] at hBound
    have raw : χ x*‖orderedWordJet axis (u t) x 0‖ ≤ H := by
      have w₀ : weight 0 A 1 = 1 := by norm_num [weight]
      rw [w₀,mul_one] at hBound
      exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hBound
    let i : Fin 0 → Fin 3 := Fin.elim0
    have proj : (orderedWordJet axis (u t) x 0) i = u t x := by rfl
    have h := (PiLp.norm_apply_le (p := (2:ℝ≥0∞)) (orderedWordJet axis (u t) x 0) i)
    rw [proj] at h
    have cap : χ x*‖u t x‖ ≤ H := (mul_le_mul_of_nonneg_left h (zero_le_one.trans (weightOne x))).trans raw
    have first := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (u t x))
      (zero_le_one.trans (weightOne x))
    have second := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (u t x))
      (zero_le_one.trans (weightOne x))
    rw [mul_add,two_mul]
    exact add_le_add (first.trans cap) (second.trans cap)
  · intro t l
    let i : Fin l.length → Fin 3 := l.get
    let eval : FiniteL2Array (Fin l.length → Fin 3) AcousticFibre →L[ℝ] AcousticFibre :=
      PiLp.proj 2 (fun _ : Fin l.length → Fin 3 => AcousticFibre) i
    have hRaw := ((state 0 t).2.1 l.length).1
    rw [read t] at hRaw
    have hJet : MemLp (fun x => orderedWordJet axis (u t) x l.length) 2 (volume : Measure Space) :=
      hRaw.mono_measure hMeasure
    have hEval : MemLp (eval ∘ fun x => orderedWordJet axis (u t) x l.length) 2 (volume : Measure Space) :=
      eval.comp_memLp' hJet
    have evalEq : (eval ∘ fun x => orderedWordJet axis (u t) x l.length) = orderedDerivative (l.map axis) (u t) := by
      funext x
      change orderedDerivative (List.ofFn (axis ∘ l.get)) (u t) x = _
      rw [← List.map_ofFn, List.ofFn_get]
    rw [evalEq] at hEval
    have project {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : AcousticFibre →L[ℝ] E) :
        MemLp (orderedDerivative (l.map axis) (P ∘ u t)) 2 volume := by
      have eq : orderedDerivative (l.map axis) (P ∘ u t) = P ∘ orderedDerivative (l.map axis) (u t) :=
        funext fun x => orderedDerivative_map isOpen_univ (l.map axis) P (smooth t).contDiffOn (mem_univ x)
      rw [eq]
      exact P.comp_memLp' hEval
    exact ⟨project (WithLp.sndL 2 ℝ ℝ Space),project (WithLp.fstL 2 ℝ ℝ Space)⟩

end ChaplyginBlowup.Acoustic
