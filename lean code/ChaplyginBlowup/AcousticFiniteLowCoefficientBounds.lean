import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.SmoothFourierCoefficientWords
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.AcousticEnergyCurve
import ChaplyginBlowup.AcousticWeightedForces
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Fixed low spatial Sobolev orders give bounds on the actual coefficients
used in the ordinary acoustic source estimates. Only three weak derivatives
of the background and two of the mass residual are used. The actual spatial
Jacobian is identified from the weak derivative of the original velocity
representative; it is not supplied as a separate assumption. -/

noncomputable section

open Set Filter MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem continuous_le_of_ae_le {f : Space → ℝ} (hf : Continuous f)
    {M : ℝ} (h : ∀ᵐ x ∂(volume : Measure Space), f x ≤ M) : ∀ x, f x ≤ M := by
  have hEq : (fun x => max (f x) M) =ᵐ[volume] fun _ => M :=
    h.mono fun _ hx => max_eq_right hx
  have hAll := Measure.eq_of_ae_eq hEq (hf.max continuous_const) continuous_const
  intro x
  exact (le_max_left (f x) M).trans_eq (congrFun hAll x)

private theorem traceWord_norm_le_sobolevSize
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {T : ℝ} (U : List Space → Trace T (HilbertSpatialL2 K))
    (t : Icc (0:ℝ) T) {m : ℕ} (l : List (Fin 3)) (hl : l.length ≤ m) :
    ‖U (l.map axis) t‖ ≤ ‖spatialSobolevTraceSize U m‖ := by
  refine ((U (l.map axis)).norm_coe_le_norm t).trans ?_
  simpa only [List.ofFn_get] using
    norm_coordinate_traceWord_le_sobolevTraceSize U hl l.get

/-- Universal constants control the velocity, its actual spatial Jacobian,
and the mass residual on the closed slab from fixed finite Sobolev orders.
No time derivative or higher-order Sobolev assumption is needed. -/
theorem exists_finiteLowCoefficient_bounds :
    ∃ CvEmbed CγEmbed : ℝ, 0 < CvEmbed ∧ 0 < CγEmbed ∧
    ∀ {T : ℝ} {c γ : SpaceTime → ℝ} {v : SpaceTime → Space}
      (G : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo 3 (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → WithLp 2 (ℝ × Space)) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, Continuous (fun x => γ (t,x))) →
    let Nv := ‖spatialSobolevTraceSize G 3‖
    let Nγ := ‖spatialSobolevTraceSize Γ 2‖
    ∀ (t : Icc (0:ℝ) T) (x : Space),
      ‖v (t,x)‖ ≤ 12*CvEmbed*Nv ∧
      ‖velocityJacobian v (t,x)‖ ≤ 36*CvEmbed*Nv ∧
      |γ (t,x)| ≤ 12*CγEmbed*Nγ := by
  obtain ⟨Cv,hCv,hSupV⟩ := exists_weakHilbert_wordEssSupBound (K := Space)
  obtain ⟨Cγ,hCγ,hSupΓ⟩ := exists_weakHilbert_wordEssSupBound (K := ℝ)
  refine ⟨Cv,Cγ,hCv,hCγ,?_⟩
  intro T c γ v G Γ hG hΓ hG₀ hΓ₀ hv hγ Nv Nγ t x
  let S := WithLp.sndL 2 ℝ ℝ Space
  let P := S.compLpL 2 (volume : Measure Space)
  let Vt (l : List Space) := P (G l t)
  have hS : ‖S‖ ≤ 1 := by
    apply S.opNorm_le_bound zero_le_one
    intro z
    change ‖z.snd‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z
  have hP (f : EnergySpace) : ‖P f‖ ≤ ‖f‖ := by
    simpa only [one_mul] using
      P.le_of_opNorm_le (S.norm_compLpL_le.trans hS) f
  have hVWeak : ∀ l : List Space, l.length < 3 → ∀ e,
      IsSpatialWeakDerivative e (Vt l) (Vt (e::l)) :=
    fun l hl e => (hG t l e hl).compLpL S
  have hV₀ : (Vt [] : Space → Space) =ᵐ[volume] fun y => v (t,y) := by
    filter_upwards [S.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (G [] t),hG₀ t]
      with y hS₀ hG₀y
    change P (G [] t) y = v (t,y)
    calc
      _ = S (G [] t y) := hS₀
      _ = S (energyPairMap (c (t,y)-1,v (t,y))) := congrArg S hG₀y
      _ = v (t,y) := rfl
  have hVWord (l : List (Fin 3)) (hl : l.length ≤ 3) : ‖Vt (l.map axis)‖ ≤ Nv :=
    (hP _).trans (traceWord_norm_le_sobolevSize G t l hl)
  have hVBound (l : List (Fin 3)) (hl : l.length ≤ 1) :
      ∀ᵐ y ∂(volume : Measure Space), ‖Vt (l.map axis) y‖ ≤ 12*Cv*Nv := by
    have h := (hSupV Vt 3 hVWeak (l.map axis) (by
      simp only [List.length_map]
      omega)).1
    apply h.mono
    intro y hy
    have hSum : (∑ i : Fin 3, (‖Vt (l.map axis)‖+
        2*‖Vt (axis i::l.map axis)‖+‖Vt (axis i::axis i::l.map axis)‖)) ≤ 12*Nv := by
      calc
        _ ≤ ∑ _i : Fin 3, (Nv+2*Nv+Nv) := by
          apply sum_le_sum
          intro i _
          have h₀ := hVWord l (by omega)
          have h₁ : ‖Vt (axis i::l.map axis)‖ ≤ Nv := by
            simpa only [List.map_cons] using hVWord (i::l) (by simp only [List.length_cons]; omega)
          have h₂ : ‖Vt (axis i::axis i::l.map axis)‖ ≤ Nv := by
            simpa only [List.map_cons] using hVWord (i::i::l) (by simp only [List.length_cons]; omega)
          exact add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ zero_le_two)) h₂
        _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    exact hy.trans ((mul_le_mul_of_nonneg_left hSum hCv.le).trans_eq (by ring))
  have hVae : ∀ᵐ y ∂(volume : Measure Space), ‖v (t,y)‖ ≤ 12*Cv*Nv := by
    filter_upwards [hV₀,hVBound [] (by simp)] with y hy hb
    simpa only [List.map_nil,hy] using hb
  have hDerivative (i : Fin 3) :
      (Vt [axis i] : Space → Space) =ᵐ[volume]
        fun y => fderiv ℝ (fun z => v (t,z)) y (axis i) :=
    (hVWeak [] (by simp) (axis i)).ae_eq_fderiv_of_contDiff (hv t) hV₀
  have hDirection (i : Fin 3) : ∀ᵐ y ∂(volume : Measure Space),
      ‖velocityJacobian v (t,y) (axis i)‖ ≤ 12*Cv*Nv := by
    filter_upwards [hDerivative i,hVBound [i] (by simp)] with y hy hb
    change ‖fderiv ℝ (fun z => v (t,z)) y (axis i)‖ ≤ _
    rw [← hy]
    simpa only [List.map_cons,List.map_nil] using hb
  have hDae : ∀ᵐ y ∂(volume : Measure Space),
      ‖velocityJacobian v (t,y)‖ ≤ 36*Cv*Nv := by
    filter_upwards [ae_all_iff.mpr hDirection] with y hy
    change ‖fderiv ℝ (fun z => v (t,z)) y‖ ≤ _
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_le_sum_coordinateWord 1 (hv t) y).trans ?_
    calc
      _ ≤ ∑ _w : Fin 1 → Fin 3, 12*Cv*Nv := by
        apply sum_le_sum
        intro w _
        rw [List.ofFn_succ]
        simpa only [List.ofFn_zero,List.map_cons,List.map_nil,orderedDerivative,directional,
          velocityJacobian] using hy (w 0)
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
        norm_num <;> ring
  have hΓWord (l : List (Fin 3)) (hl : l.length ≤ 2) : ‖Γ (l.map axis) t‖ ≤ Nγ :=
    traceWord_norm_le_sobolevSize Γ t l hl
  have hΓae : ∀ᵐ y ∂(volume : Measure Space), ‖Γ [] t y‖ ≤ 12*Cγ*Nγ := by
    have h := (hSupΓ (fun l => Γ l t) 2 (fun l hl e => hΓ t l e hl) [] (by simp)).1
    apply h.mono
    intro y hy
    have hSum : (∑ i : Fin 3, (‖Γ [] t‖+2*‖Γ [axis i] t‖+‖Γ [axis i,axis i] t‖)) ≤ 12*Nγ := by
      calc
        _ ≤ ∑ _i : Fin 3, (Nγ+2*Nγ+Nγ) := by
          apply sum_le_sum
          intro i _
          exact add_le_add
            (add_le_add (hΓWord [] (by simp))
              (mul_le_mul_of_nonneg_left (hΓWord [i] (by simp)) zero_le_two))
            (hΓWord [i,i] (by simp))
        _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    exact hy.trans ((mul_le_mul_of_nonneg_left hSum hCγ.le).trans_eq (by ring))
  have hγae : ∀ᵐ y ∂(volume : Measure Space), ‖γ (t,y)‖ ≤ 12*Cγ*Nγ := by
    filter_upwards [hΓ₀ t,hΓae] with y hy hb
    rwa [hy] at hb
  have hDcont : Continuous (fun y => ‖velocityJacobian v (t,y)‖) := by
    change Continuous (fun y => ‖fderiv ℝ (fun z => v (t,z)) y‖)
    exact ((hv t).continuous_fderiv (by simp)).norm
  refine ⟨continuous_le_of_ae_le (hv t).continuous.norm hVae x,
    continuous_le_of_ae_le hDcont hDae x,?_⟩
  simpa only [Real.norm_eq_abs] using continuous_le_of_ae_le (hγ t).norm hγae x

end ChaplyginBlowup.Acoustic
