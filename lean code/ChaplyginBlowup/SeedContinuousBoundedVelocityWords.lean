import ChaplyginBlowup.SeedPhysicalVelocityTimeJets
import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.OrderedSpatialMultiplication
import ChaplyginBlowup.SpatialCoefficientTraceContinuity

/-! The velocity of the seed supplies the time-continuous bounded spatial
words used in the estimate of its two-time particle maps. The time rate of
each word is estimated on the closed slab from the same physical velocity. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic

theorem WeightedSeedStateClass.continuous_bounded_velocity_words {T a R B : ℝ} {f : Flow}
    (hT : 0 < T) (ha : 0 ≤ a) (state : WeightedSeedStateClass f T a R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space))) :
    ∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : Icc (0:ℝ) T) x => f.v t x) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let v := Function.uncurry f.v
  let D (F : SpaceTime → Space) (z : SpaceTime) := fderivWithin ℝ F S z (1,0)
  have hi := uniqueDiffOn_Icc hT
  have hs : UniqueDiffOn ℝ S := hi.prod uniqueDiffOn_univ
  have sv : ContDiffOn ℝ ∞ v S := smooth.fst
  have sd : ContDiffOn ℝ ∞ (D v) S := (sv.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have slices {F : SpaceTime → Space} (sm : ContDiffOn ℝ ∞ F S) (t : I) :
      ContDiff ℝ ∞ (fun x => F (t,x)) :=
    sm.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  have along {F : SpaceTime → Space} (sm : ContDiffOn ℝ ∞ F S) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => F (s,x)) (D F (t,x)) I (t:ℝ) := by
    have path : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I (t:ℝ) :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
    have base : HasFDerivWithinAt F (fderivWithin ℝ F S (t,x)) S (t,x) :=
      ((sm.differentiableOn (by simp)) (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (l := F) (l' := fderivWithin ℝ F S (t,x))
      (f := fun s : ℝ => (s,x)) (t:ℝ) base path (fun _ h => ⟨h,mem_univ x⟩)
  obtain ⟨H,K,A,hH,hK,hA,_,bounds⟩ := state.physical_velocity_time_jets hT smooth
  let C (m : ℕ) := H*K^m*(m.factorial:ℝ)^2*Real.exp (A*(m:ℝ)^16)
  have weightOne (x : Space) : 1 ≤ conjugatingWeight a R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have cap (i : Fin 3) (t : I) (m : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin i.val (fun s => f.v s y) I (t:ℝ)) x‖ ≤ C m :=
    (le_mul_of_one_le_left (norm_nonneg _) (weightOne x)).trans ((bounds i m t).2.2 x)
  have raw (t : I) (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m (f.v t) x‖ ≤ C m := by
    simpa only [Fin.val_zero,iteratedDerivWithin_zero] using cap 0 t m x
  have dcap (t : I) (m : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ m (fun y => D v (t,y)) x‖ ≤ C m := by
    have id : (fun y => derivWithin (fun s => f.v s y) I (t:ℝ)) = fun y => D v (t,y) :=
      funext fun y => (along sv t y).derivWithin (hi t t.property)
    simpa only [show (1 : Fin 3).val = 1 from rfl,iteratedDerivWithin_one,id] using cap 1 t m x
  intro n l _
  let ds : List SpaceTime := l.map fun e => (0,e)
  let q := orderedDerivativeWithin S ds v
  let M := C l.length * ∏ i : Fin l.length, ‖l.get i‖
  have point0 (t : I) (x : Space) : ‖orderedDerivative l (f.v t) x‖ ≤ M :=
    orderedDerivative_norm_le_of_tensor_bound (slices sv t) C (raw t) l x
  have point1 (t : I) (x : Space) : ‖orderedDerivative l (fun y => D v (t,y)) x‖ ≤ M :=
    orderedDerivative_norm_le_of_tensor_bound (slices sd t) C (dcap t) l x
  have M0 : 0 ≤ M := (norm_nonneg _).trans (point0 ⟨0,le_rfl,hT.le⟩ 0)
  have sq : ContDiffOn ℝ ∞ q S := orderedDerivativeWithin_contDiffOn hs sv ds
  have slot (t : I) (x : Space) : q (t,x) = orderedDerivative l (f.v t) x :=
    orderedDerivativeWithin_spaceSlice hi sv t.property l x
  have rate (t : I) (x : Space) : D q (t,x) = orderedDerivative l (fun y => D v (t,y)) x :=
    ((orderedDerivativeWithin_slab_directional hT ds (1,0) sv) (show (↑t,x) ∈ S from ⟨t.property,mem_univ _⟩)).symm.trans
      (orderedDerivativeWithin_spaceSlice hi sd t.property l x)
  let F (t : I) : Space →ᵇ Space := BoundedContinuousFunction.ofNormedAddCommGroup
    (orderedDerivative l (f.v t))
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (slices sv t).contDiffOn)).continuous M (point0 t)
  refine ⟨F,?_,fun _ _ => rfl⟩
  apply (show LipschitzWith ⟨M,M0⟩ F from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro t s
  apply (BoundedContinuousFunction.dist_le (mul_nonneg M0 dist_nonneg)).mpr
  intro x
  change dist (orderedDerivative l (f.v t) x) (orderedDerivative l (f.v s) x) ≤ M*dist t s
  rw [← slot t,← slot s,dist_eq_norm]
  apply (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => q (u,x)) (f' := fun u => D q (u,x))
    (fun u hu => along sq ⟨u,hu⟩ x) _ s.property t.property
  intro u hu
  exact (congrArg norm (rate ⟨u,hu⟩ x)).le.trans (point1 ⟨u,hu⟩ x)

end ChaplyginBlowup.Seed
