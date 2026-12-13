import ChaplyginBlowup.MollifiedSliceBounds
import ChaplyginBlowup.AcousticCompactFluxLimit
import ChaplyginBlowup.WeightedSourceExterior
import ChaplyginBlowup.SmoothCanonicalPotential

/-! The mollified potential has an L² gradient and satisfies the Hardy bound, hence admits a canonical L⁶ representative in the homogeneous Sobolev space. -/
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem smoothingRadius_le_one (n : ℕ) : smoothingRadius n ≤ 1 := by
  unfold smoothingRadius
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem ordinary_mollified_slice_memLp {u : SpaceTime → E}
    (hm : AEStronglyMeasurable u volume) (hf : ordinaryNorm volume u ≠ ⊤) (n : ℕ) (t : ℝ) :
    MemLp (fun x => mollify (smoothingKernel n) u (t,x)) 2 volume := by
  obtain ⟨C,hC,hb⟩ := mollify_slice_bound (E := E) n
  have hJ := smooth_mollify (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1
    (ordinary_locallyIntegrable hm hf)
  exact ⟨(hJ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
    (hb hm t).trans_lt (ENNReal.mul_lt_top hC.lt_top hf.lt_top)⟩

/-- Local integrability suffices inside the unit ball. Outside it the ordinary
norm controls every slice of each fixed regularization. -/
theorem mollify_slice_memLp_of_exterior {u : SpaceTime → E}
    (hu : LocallyIntegrable u volume) (hf : ordinaryNorm volume (spatialExterior u) ≠ ⊤) (n : ℕ) (t : ℝ) :
    MemLp (fun x => mollify (smoothingKernel n) u (t,x)) 2 volume := by
  let S := {z : SpaceTime | 1 ≤ ‖z.2‖}
  let w := Sᶜ.indicator u
  let v := spatialExterior u
  have hw : LocallyIntegrable w volume := hu.indicator measurableSet_spatialExterior.compl
  have hv : LocallyIntegrable v volume := hu.indicator measurableSet_spatialExterior
  have hsum : u = fun z => w z + v z := by
    funext z
    by_cases hz : 1 ≤ ‖z.2‖ <;> simp [w,v,S,spatialExterior,hz]
  have hw0 (z : SpaceTime) (hz : 1 < ‖z.2‖) : w z = 0 :=
    indicator_of_notMem (not_not_intro hz.le) _
  obtain ⟨hκ,hK,_⟩ := smoothingKernel_properties n
  have hc : Continuous (fun x : Space => mollify (smoothingKernel n) w (t,x)) :=
    (smooth_mollify hκ hK hw).continuous.comp (continuous_const.prodMk continuous_id)
  have hcompact : HasCompactSupport (fun x : Space => mollify (smoothingKernel n) w (t,x)) := by
    apply (isCompact_closedBall (0 : Space) 2).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra h
    have hx' : 2 < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using h
    exact hx (mollify_zero_outside (smoothingRadius_le_one n) hw0 (z := (t,x)) (by norm_num; exact hx'))
  have h₂ := ordinary_mollified_slice_memLp hv.aestronglyMeasurable hf n t
  have he : (fun x => mollify (smoothingKernel n) u (t,x)) =ᵐ[volume]
      (fun x => mollify (smoothingKernel n) w (t,x)) + (fun x => mollify (smoothingKernel n) v (t,x)) := by
    apply Eventually.of_forall
    intro x
    exact (congrArg (fun f => mollify (smoothingKernel n) f (t,x)) hsum).trans
      (mollify_add hκ.continuous hK hw hv (t,x))
  exact (memLp_congr_ae he).mpr ((hc.memLp_of_hasCompactSupport (p := 2) hcompact).add h₂)

private theorem radial_mollify_bound {ψ : SpaceTime → ℝ} (hψ : LocallyIntegrable ψ volume)
    (hTail : LocallyIntegrable (spatialExterior (fun z : SpaceTime => ψ z / ‖z.2‖)) volume)
    (n : ℕ) (t : ℝ) {x : Space} (hx : 2 < ‖x‖) :
    ‖mollify (smoothingKernel n) ψ (t,x) / ‖x‖‖ ≤
      2 * mollify (smoothingKernel n) (fun z => ‖spatialExterior (fun w : SpaceTime => ψ w / ‖w.2‖) z‖) (t,x) := by
  let z : SpaceTime := (t,x)
  let κ := smoothingKernel n
  let g (w : SpaceTime) := ‖spatialExterior (fun y : SpaceTime => ψ y / ‖y.2‖) w‖
  obtain ⟨hκ,hK,hpos,_⟩ := smoothingKernel_properties n
  have hI := mollify_integrable hκ.continuous hK hψ z
  have hTail' : LocallyIntegrable g volume := by
    intro y
    obtain ⟨S,hS,hf⟩ := hTail y
    exact ⟨S,hS,hf.norm⟩
  have hG := mollify_integrable hκ.continuous hK hTail' z
  have hdom (w : SpaceTime) : ‖κ (z-w) • ψ w‖ / ‖x‖ ≤ 2 * (κ (z-w) • g w) := by
    by_cases hzero : κ (z-w) = 0
    · simp [hzero]
    have hd : ‖x-w.2‖ ≤ 1 :=
      (norm_snd_le (z-w)).trans ((smoothingKernel_displacement hzero).trans (smoothingRadius_le_one n))
    have hlo : 1 ≤ ‖w.2‖ := by linarith [norm_sub_norm_le x w.2]
    have hhi : ‖w.2‖ ≤ 2 * ‖x‖ := by linarith [norm_sub_norm_le w.2 x, norm_sub_rev w.2 x]
    have hx₀ : 0 < ‖x‖ := by linarith
    have hw₀ : 0 < ‖w.2‖ := by linarith
    have hg : g w = ‖ψ w‖ / ‖w.2‖ := by
      simp only [g,spatialExterior,indicator_of_mem (show w ∈ {y : SpaceTime | 1 ≤ ‖y.2‖} from hlo),
        norm_div, norm_norm]
    have hv : ‖ψ w‖ / ‖x‖ ≤ 2 * (‖ψ w‖ / ‖w.2‖) := by
      calc
        _ = (‖ψ w‖ / ‖w.2‖) * (‖w.2‖ / ‖x‖) := by field_simp
        _ ≤ (‖ψ w‖ / ‖w.2‖) * 2 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hx₀).mpr hhi) (by positivity)
        _ = _ := mul_comm _ _
    rw [hg,norm_smul,Real.norm_of_nonneg (hpos _),smul_eq_mul,mul_div_assoc,mul_left_comm 2 (κ (z-w))]
    exact mul_le_mul_of_nonneg_left hv (hpos _)
  calc
    _ = ‖∫ w, κ (z-w) • ψ w‖ / ‖x‖ := by
      change ‖(∫ w, κ (z-w) • ψ w) / ‖x‖‖ = _
      rw [norm_div, norm_norm]
    _ ≤ (∫ w, ‖κ (z-w) • ψ w‖) / ‖x‖ :=
      div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ = ∫ w, ‖κ (z-w) • ψ w‖ / ‖x‖ := (integral_div _ _).symm
    _ ≤ ∫ w, 2 * (κ (z-w) • g w) :=
      integral_mono (hI.norm.div_const _) (hG.const_mul _) hdom
    _ = _ := integral_const_mul _ _

theorem smooth_radial_memLp_of_exterior_bound {u J : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    (hJ : MemLp J 2 volume) (hbound : ∀ x, 2 < ‖x‖ → ‖u x / ‖x‖‖ ≤ ‖J x‖) :
    MemLp (fun x => u x / ‖x‖) 2 volume := by
  let φ : ScalarTest := ⟨fun x => outerCutoff 2 x * u x, (outerCutoff_smooth _).mul hu,
    (outerCutoff_compact (by norm_num : (0:ℝ) < 2)).mul_right, fun _ _ => trivial⟩
  have hφ : MemLp (fun x => φ x / ‖x‖) 2 volume :=
    ⟨(φ.continuous.measurable.div continuous_norm.measurable).aestronglyMeasurable,
      (Hardy.test_hardy φ).trans_lt
        (ENNReal.mul_lt_top (by norm_num) (gradient_memLp φ.contDiff φ.hasCompactSupport).2)⟩
  refine (hφ.norm.add hJ.norm).mono' (hu.continuous.measurable.div continuous_norm.measurable).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  change ‖u x / ‖x‖‖ ≤ ‖φ x / ‖x‖‖ + ‖J x‖
  by_cases hx : ‖x‖ ≤ 2
  · have he : φ x = u x := by
      change outerCutoff 2 x * u x = u x
      rw [outerCutoff_inner (by norm_num : (0:ℝ) < 2) hx,one_mul]
    rw [he]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · exact (hbound x (lt_of_not_ge hx)).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- The radial Hardy quantity of the regularized potential has finite L² norm
at every time. The small ball uses the actual compactly cut, smooth potential. -/
theorem mollified_radial_slice_memLp {ψ : SpaceTime → ℝ} (hψ : LocallyIntegrable ψ volume)
    (hTail : AEStronglyMeasurable (spatialExterior (fun z : SpaceTime => ψ z / ‖z.2‖)) volume)
    (hFin : ordinaryNorm volume (spatialExterior (fun z : SpaceTime => ψ z / ‖z.2‖)) ≠ ⊤)
    (n : ℕ) (t : ℝ) :
    MemLp (fun x => mollify (smoothingKernel n) ψ (t,x) / ‖x‖) 2 volume := by
  let u (x : Space) := mollify (smoothingKernel n) ψ (t,x)
  let f := spatialExterior (fun z : SpaceTime => ψ z / ‖z.2‖)
  obtain ⟨hκ,hK,_⟩ := smoothingKernel_properties n
  have hu : ContDiff ℝ ∞ u := (smooth_mollify hκ hK hψ).comp (contDiff_const.prodMk contDiff_id)
  let J (x : Space) := mollify (smoothingKernel n) (fun z => ‖f z‖) (t,x)
  have hJ : MemLp J 2 volume := ordinary_mollified_slice_memLp hTail.norm
    (by simpa only [ordinaryNorm,eLpNorm_norm] using hFin) n t
  apply smooth_radial_memLp_of_exterior_bound hu (hJ.const_smul (2:ℝ))
  intro x hx
  refine (radial_mollify_bound hψ (ordinary_locallyIntegrable hTail hFin) n t hx).trans ?_
  change 2 * J x ≤ ‖(2 : ℝ) • J x‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (le_abs_self (J x)) (by norm_num)

end ChaplyginBlowup.Acoustic
