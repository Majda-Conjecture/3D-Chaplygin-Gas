import ChaplyginBlowup.SoundMeanJointRegularity
import ChaplyginBlowup.SoundMeanEnergy
import ChaplyginBlowup.SoundMeanFinitePropagation

/-! The true zero-data mean profile has compact spatial support on the
closed slab. All coefficients and speed bounds are evaluated on the
actual time traces used in its equation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 10500000 in
theorem exists_compactSupport_soundMean_traceEquation {T : ℝ} (hT : 0 < T)
    {K : Set Space} (hK : IsCompact K) {F : SpaceTime → AcousticFibre}
    (hF : ∀ t ∈ Icc 0 T, ∀ x ∉ K, F (t,x) = 0)
    (Z Zd U Ud : Word → Trace T Cᵇ)
    (hZx : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x)
    (hUx : ∀ l t x, HasFDerivAt (U l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => U (i::l) t x)) x)
    (hZt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (Z l))
        (Zd l t) (Icc 0 T) t)
    (hUt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U l))
        (Ud l t) (Icc 0 T) t)
    (hInit : U [] (leftEndpoint hT.le) = 0)
    (hEq : ∀ (t : Icc (0:ℝ) T) x, Ud [] t x =
        (∑ i, soundPrincipal (axis i) (soundRest+Z [] t x) (U [i] t x))+
        linearSoundLowerFromSpatialDerivative (soundSpatialDifferential (fun i => Z [i] t x))
          (U [] t x)+F (t,x)) :
    ∃ R speed : ℝ, 0 < R ∧ 0 ≤ speed ∧
      ∀ t : Icc (0:ℝ) T, tsupport (U [] t : Space → AcousticFibre) ⊆
        Metric.closedBall 0 (R+speed*t) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let u (z : SpaceTime) := traceExtension hT.le (U []) z.1 z.2
  let z₀ (z : SpaceTime) := traceExtension hT.le (Z []) z.1 z.2
  let z (y : SpaceTime) := soundRest+z₀ y
  let b (y : SpaceTime) := linearSoundLowerFromSpatialDerivative
    (soundSpatialDifferential (fun i => traceExtension hT.le (Z [i]) y.1 y.2))
  have hOpen : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hSub : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hRep (V : Trace T Cᵇ) (t : I) (x : Space) : traceExtension hT.le V t x = V t x := by
    simp only [traceExtension,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
  obtain ⟨hU,hUr⟩ := soundMean_trace_contDiffOn_one hT U Ud hUx hUt []
  obtain ⟨hZ,hZr⟩ := soundMean_trace_contDiffOn_one hT Z Zd hZx hZt []
  have fWithin_eq (P : SpaceTime → AcousticFibre) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      fderivWithin ℝ P S (t,x) = fderiv ℝ P (t,x) :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hOpen.mem_nhds (show (t,x) ∈ O from ⟨ht,mem_univ x⟩)) hSub)
  have hUread (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
      fderiv ℝ u (t,x) (1,0) = Ud [] s x ∧
        ∀ i, fderiv ℝ u (t,x) (spatialDirection i) = U [i] s x := by
    intro s
    have h := hUr s x
    rw [fWithin_eq u t ht x] at h
    exact h
  have hZread (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (i : Fin 3) :
      fderiv ℝ z (t,x) (spatialDirection i) = Z [i] (⟨t,Ioo_subset_Icc_self ht⟩ : I) x := by
    have hC : DifferentiableAt ℝ z₀ (t,x) :=
      ((hZ.mono hSub).contDiffAt (hOpen.mem_nhds (show (t,x) ∈ O from ⟨ht,mem_univ x⟩))).differentiableAt one_ne_zero
    have h := (hZr ⟨t,Ioo_subset_Icc_self ht⟩ x).2 i
    rw [fWithin_eq z₀ t ht x] at h
    have he : fderiv ℝ z (t,x) = fderiv ℝ z₀ (t,x) := (hC.hasFDerivAt.const_add _).fderiv
    exact congrArg (fun L : SpaceTime →L[ℝ] AcousticFibre => L (spatialDirection i)) he |>.trans h
  have hBound (V : Word → Trace T Cᵇ) (l : Word) (t : I) (x : Space) : ‖V l t x‖ ≤ ‖V l‖ :=
    ((V l t).norm_coe_le_norm x).trans ((V l).norm_coe_le_norm t)
  let K₁ := ∑ i : Fin 3, ‖Z [i]‖
  let N := ‖linearSoundLowerFromSpatialDerivative‖*K₁
  let speed := (‖WithLp.sndL 2 ℝ ℝ Space‖+‖WithLp.fstL 2 ℝ ℝ Space‖)*(‖soundRest‖+‖Z []‖)
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun i _ => norm_nonneg (Z [i])
  have hN : 0 ≤ N := mul_nonneg (norm_nonneg linearSoundLowerFromSpatialDerivative) hK₁
  have hSpeed : 0 ≤ speed := by dsimp only [speed]; positivity
  obtain ⟨R,hRp,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0:Space)
  refine ⟨R,speed,hRp,hSpeed,?_⟩
  have hSupp := tsupport_soundMean_subset_of_uniform_source_support (R := R) (B := b) (Z := z) (U := u) (F := F)
    hSpeed hK₁ hN hU.continuousOn (hU.mono hSub) ((contDiffOn_const.add hZ).mono hSub)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    have hEqU : (U [] t : Space → AcousticFibre) = fun x => u (t,x) := funext fun x => (hRep (U []) t x).symm
    rw [hEqU]
    exact hSupp t t.property
  · intro t ht x
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    obtain ⟨hUtime,hUspace⟩ := hUread t ht x
    rw [hUtime]
    simp only [hUspace]
    have hExt (V : Trace T Cᵇ) : traceExtension hT.le V t x = V s x := hRep V s x
    simpa only [z,z₀,b,u,hExt,add_assoc] using hEq s x
  · intro t ht x
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have h : ‖z (t,x)‖ ≤ ‖soundRest‖+‖Z []‖ := by
      change ‖soundRest+traceExtension hT.le (Z []) t x‖ ≤ _
      rw [show traceExtension hT.le (Z []) t x = Z [] s x from hRep (Z []) s x]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hBound Z [] s x))
    have h₁ := ((WithLp.sndL 2 ℝ ℝ Space).le_opNorm (z (t,x))).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    have h₂ := ((WithLp.fstL 2 ℝ ℝ Space).le_opNorm (z (t,x))).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    rw [show speed = _ from add_mul ..]
    change ‖(z (t,x)).snd‖ ≤ _ at h₁
    change ‖(z (t,x)).fst‖ ≤ _ at h₂
    exact add_le_add h₁ (by simpa only [Real.norm_eq_abs] using h₂)
  · intro t ht x i
    rw [hZread t ht x i]
    exact (hBound Z [i] ⟨t,Ioo_subset_Icc_self ht⟩ x).trans
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (Z [j])) (Finset.mem_univ i))
  · intro t ht x
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    let q (i : Fin 3) := Z [i] s x
    have h₀ : soundSpatialDifferential (fun _ => (0:AcousticFibre)) = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [soundSpatialDifferential_apply,smul_zero,Finset.sum_const_zero,zero_apply]
    have hn : ‖soundSpatialDifferential q‖ ≤ ∑ i, ‖q i‖ := by
      simpa only [h₀,sub_zero] using soundSpatialDifferential_sub_le q (fun _ => 0)
    have he : (fun i => traceExtension hT.le (Z [i]) t x) = q := funext fun i => hRep (Z [i]) s x
    change ‖linearSoundLowerFromSpatialDerivative (soundSpatialDifferential _)‖ ≤ _
    rw [he]
    exact (linearSoundLowerFromSpatialDerivative.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hn.trans (Finset.sum_le_sum fun i _ => hBound Z [i] s x)) (norm_nonneg _))
  · intro t ht x hx
    apply hF t (Ioo_subset_Icc_self ht) x
    intro hk
    exact hx.not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hKR hk)
  · intro x _
    rw [show u (0,x) = U [] (leftEndpoint hT.le) x from hRep (U []) (leftEndpoint hT.le) x,
      hInit]
    rfl

end ChaplyginBlowup.Acoustic
