import ChaplyginBlowup.OuterSeedFlowSpatialClass
import ChaplyginBlowup.DerivativeWeightRingInverse
import ChaplyginBlowup.DerivativeWeightProduct
import ChaplyginBlowup.GramProjection

/-! Spatial jets of the Gram generator from the actual forward map and
its Eulerian velocity. The inverse Gram bound uses the same inverse
particle differential as the normal and the frame. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Variational DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

private theorem weight_le_of_caps {A B r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q)
    (hAB : A ≤ B) (n : ℕ) : weight n A r ≤ weight n B q := by
  have hq := hr.trans hrq
  unfold weight
  gcongr

private theorem comp_jets_le {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : Set Space} {y : Space} (hy : y ∈ L) (hL : UniqueDiffOn ℝ L)
    {F : Space → V →L[ℝ] W} {G : Space → U →L[ℝ] V}
    (hFs : ContDiffOn ℝ ∞ F L) (hGs : ContDiffOn ℝ ∞ G L)
    {A r c d : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF : ∀ n, ‖iteratedFDerivWithin ℝ n F L y‖ ≤ c*weight n A r)
    (hG : ∀ n, ‖iteratedFDerivWithin ℝ n G L y‖ ≤ d*weight n A r) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun z => (F z).comp (G z)) L y‖ ≤ 3*c*d*weight n A r := by
  simpa only [max_self,compL_apply] using
    norm_iteratedFDerivWithin_bilinear_le_weight (compL ℝ U V W) (norm_compL_le ℝ U V W)
      hy hL hFs hGs hA hr hr hc hd hF hG n

private theorem gram_inverse_opNorm_le {Q : P₂ →L[ℝ] Space} {K : ℝ} (hK : 1 ≤ K)
    (hQ : ∀ u : P₂, ‖u‖ ≤ K*‖Q u‖) (hUnit : IsUnit (gramOperator Q)) :
    ‖Ring.inverse (gramOperator Q)‖ ≤ K^2 := by
  have hK₀ := zero_le_one.trans hK
  apply opNorm_le_bound _ (sq_nonneg _)
  intro w
  let u := Ring.inverse (gramOperator Q) w
  change ‖u‖ ≤ K^2*‖w‖
  have hu : gramOperator Q u = w := by
    change (gramOperator Q * Ring.inverse (gramOperator Q)) w = _
    rw [Ring.mul_inverse_cancel _ hUnit]
    rfl
  have hCoercive : ‖Q u‖^2 ≤ ‖w‖*‖u‖ := calc
    _ = ⟪gramOperator Q u,u⟫_ℝ := by rw [gramOperator_inner,real_inner_self_eq_norm_sq]
    _ = ⟪w,u⟫_ℝ := by rw [hu]
    _ ≤ _ := real_inner_le_norm _ _
  have hSquare : ‖u‖^2 ≤ (K^2*‖w‖)*‖u‖ := calc
    _ ≤ (K*‖Q u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hQ u) 2
    _ = K^2*‖Q u‖^2 := by ring
    _ ≤ K^2*(‖w‖*‖u‖) := mul_le_mul_of_nonneg_left hCoercive (sq_nonneg _)
    _ = _ := by ring
  by_cases h : ‖u‖ = 0
  · rw [h]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h))
    rwa [← pow_two]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 18000000 in
/-- The coefficient in the actual transported-frame equation has an
all-order bound on the same closed label ball. Both the pullback of
the velocity Jacobian and the Gram inverse keep that frame. -/
theorem FirstOuterRayPhysicalFlow.gram_generator_spatial_jets_le
    {μ S ℓ K H A r : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hℓ : 0 < ℓ) (hK : 1 ≤ K) (hH : 1 ≤ H) (hA : 0 ≤ A) (hr : 1 ≤ r)
    (E : P₂ →ₗᵢ[ℝ] Space) (t : Icc (0:ℝ) (S/μ)) :
    let L := Metric.closedBall (0:Space) ℓ
    let X (z : SpaceTime) := ray.maps z.1 z.2
    let Q (y : Space) := (velocityJacobian X (t,y)).comp E.toContinuousLinearMap
    let J (y : Space) := velocityJacobian v (flowLift X (t,y))
    let G (y : Space) := -(2:ℝ) • ((Ring.inverse (gramOperator (Q y))).comp (Q y).adjoint).comp
      ((J y).comp (Q y))
    let R := 6*K^2*H^2*r^2*Real.exp A
    (∀ n : ℕ, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ H*weight n A r) →
    (∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (fun z => velocityJacobian v (t,z)) x‖ ≤ H*weight n A r) →
    (∀ n : ℕ, ∀ y : L,
      ‖iteratedFDerivWithin ℝ n Q L y‖ ≤ H*weight n A r) →
    1 ≤ R ∧ ∀ (n : ℕ) (y : L),
      ‖iteratedFDerivWithin ℝ n G L y‖ ≤ (54*K^2*H^3)*weight n A R := by
  intro L X Q J G R hX hV hQ
  let F : Space → Space := ray.maps t
  let V (x : Space) := velocityJacobian v (t,x)
  let adj := adjoint (𝕜 := ℝ) (E := P₂) (F := Space)
  let P (y : Space) := gramOperator (Q y)
  let U (y : Space) := Ring.inverse (P y)
  have hL : UniqueDiffOn ℝ L :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self hℓ)⟩
  have hF : ContDiff ℝ ∞ F := ray.smooth_forward.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  have hVs : ContDiff ℝ ∞ (fun z => v (t,z)) := ray.smooth_velocity.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  have hV' : ContDiff ℝ ∞ V := hVs.fderiv_right (by simp)
  have hJs : ContDiffOn ℝ ∞ J L := (hV'.comp hF).contDiffOn
  have hQs : ContDiffOn ℝ ∞ Q L := ((hF.fderiv_right (by simp)).clm_comp contDiff_const).contDiffOn
  have hAs : ContDiffOn ℝ ∞ (adj ∘ Q) L := adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hQs
  have hPs : ContDiffOn ℝ ∞ P L := hAs.clm_comp hQs
  have hQlow (y : L) (u : P₂) : ‖u‖ ≤ K*‖Q y u‖ := by
    have hCancel := congrArg (fun B : Space →L[ℝ] Space => B (E u))
      (Ring.inverse_mul_cancel _ (ray.regular.jacobian_isUnit t y))
    have hRead : inverseFlowJacobian X (t,y) (Q y u) = E u := hCancel
    calc
      ‖u‖ = ‖inverseFlowJacobian X (t,y) (Q y u)‖ := by rw [hRead,E.norm_map]
      _ ≤ _ := (inverseFlowJacobian X (t,y)).le_of_opNorm_le (ray.distortion t y).2 _
  have hUnit (y : Space) (hy : y ∈ L) : IsUnit (P y) := by
    apply gramOperator_isUnit _ (inv_pos.mpr (zero_lt_one.trans_le hK))
    intro u
    rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hK)]
    exact hQlow ⟨y,hy⟩ u
  have hUs : ContDiffOn ℝ ∞ U L := fun y hy => by
    obtain ⟨e,he⟩ := hUnit y hy
    have hInv : ContDiffAt ℝ ∞ (Ring.inverse : (P₂ →L[ℝ] P₂) → P₂ →L[ℝ] P₂) (P y) :=
      he ▸ contDiffAt_ringInverse ℝ e
    exact hInv.comp_contDiffWithinAt y (hPs y hy)
  let C := K^2*H^2*r
  have hK₂ : 1 ≤ K^2 := one_le_pow₀ hK
  have hH₂ : 1 ≤ H^2 := one_le_pow₀ hH
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK₂ hH₂) hr
  have hCbase : K^2*H^2 ≤ C := le_mul_of_one_le_right (by positivity) hr
  have hCH : H*r ≤ C := by
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr)
    have hP : H ≤ H^2 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : 1 ≤ 2)
    exact hP.trans
      (le_mul_of_one_le_left (sq_nonneg _) hK₂)
  have hRshape : R = r*(6*C)*Real.exp A := by dsimp only [R,C]; ring
  have hR' : r ≤ R := by
    rw [hRshape, mul_assoc]
    exact le_mul_of_one_le_right (zero_le_one.trans hr)
      (one_le_mul_of_one_le_of_one_le (by linarith only [hC]) (Real.one_le_exp hA))
  have hRJ : r*(H*r+2)*Real.exp A ≤ R := by
    rw [hRshape]
    gcongr
    linarith only [hC,hCH]
  have hRU : r*(K^2*(3*H*H)+2)*Real.exp A ≤ R := by
    rw [hRshape]
    gcongr
    nlinarith only [hC,hCbase]
  refine ⟨hr.trans hR',?_⟩
  intro n y
  have adjJets (j : ℕ) : ‖iteratedFDerivWithin ℝ j (adj ∘ Q) L y‖ ≤ H*weight j A r :=
    (adj.norm_iteratedFDerivWithin_comp_left Q hL y.property j).trans_le (hQ j y)
  have gramJets (j : ℕ) : ‖iteratedFDerivWithin ℝ j P L y‖ ≤ (3*H*H)*weight j A r :=
    comp_jets_le y.property hL hAs hQs hA (zero_le_one.trans hr)
      (zero_le_one.trans hH) (zero_le_one.trans hH) adjJets (fun k => hQ k y) j
  have invJets (j : ℕ) : ‖iteratedFDerivWithin ℝ j U L y‖ ≤ K^2*weight j A R := by
    have hBound := norm_iteratedFDerivWithin_ringInverse_le_weight y.property hL hPs hUnit
      hA (by positivity : 0 ≤ 3*H*H) (zero_le_one.trans hr)
      (gram_inverse_opNorm_le hK (hQlow y) (hUnit y y.property))
      (fun k _ => gramJets k) j
    exact hBound.trans (mul_le_mul_of_nonneg_left
      (weight_le_of_caps (by positivity) hRU le_rfl j) (sq_nonneg _))
  have jJets (j : ℕ) : ‖iteratedFDerivWithin ℝ j J L y‖ ≤ H*weight j A R := by
    have hBound := norm_iteratedFDerivWithin_comp_le_weight (g := V) y.property hL uniqueDiffOn_univ
      (fun x _ => mem_univ (F x)) hF.contDiffOn hV'.contDiffOn hA
      (zero_le_one.trans hH) (zero_le_one.trans hH) (zero_le_one.trans hr) (zero_le_one.trans hr)
      (fun m => by rw [iteratedFDerivWithin_univ]; exact hV m (F y))
      (fun m hm => by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hL
          (hF.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)) y.property]
        exact hX m hm y) j
    exact hBound.trans (mul_le_mul_of_nonneg_left
      (weight_le_of_caps (by positivity) hRJ le_rfl j) (zero_le_one.trans hH))
  have hR₀ := zero_le_one.trans (hr.trans hR')
  have hH₀ := zero_le_one.trans hH
  have enlarge (j : ℕ) : H*weight j A r ≤ H*weight j A R :=
    mul_le_mul_of_nonneg_left (weight_le_of_caps (zero_le_one.trans hr) hR' le_rfl j) hH₀
  have hLeft (j : ℕ) := comp_jets_le y.property hL hUs hAs hA hR₀
    (sq_nonneg K) hH₀ invJets (fun i => (adjJets i).trans (enlarge i)) j
  have hRight (j : ℕ) := comp_jets_le y.property hL hJs hQs hA hR₀
    hH₀ hH₀ jJets (fun i => (hQ i y).trans (enlarge i)) j
  let M (z : Space) := ((U z).comp (Q z).adjoint).comp ((J z).comp (Q z))
  have hMs : ContDiffOn ℝ ∞ M L := (hUs.clm_comp hAs).clm_comp (hJs.clm_comp hQs)
  have hCost := comp_jets_le y.property hL (hUs.clm_comp hAs) (hJs.clm_comp hQs)
    hA hR₀ (by positivity : 0 ≤ 3*K^2*H) (by positivity : 0 ≤ 3*H*H) hLeft hRight n
  change ‖iteratedFDerivWithin ℝ n ((-(2:ℝ)) • M) L y‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hMs y y.property).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) hL y.property,norm_smul]
  calc
    _ ≤ ‖-(2:ℝ)‖*(3*(3*K^2*H)*(3*H*H)*weight n A R) :=
      mul_le_mul_of_nonneg_left hCost (norm_nonneg _)
    _ = _ := by rw [norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring


set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 22000000 in
/-- Read both inputs of the first homogeneous Gram evolution from the
same physical velocity and the positive spatial jets of the same
forward map. Their radii and prefactors have one logarithmic budget. -/
theorem exists_first_ray_gram_spatial_class_of_state :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ S ℓ K aw Rw budget Hx rx Ax : ℝ} {f : Flow},
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => f.v z.1 z.2)) →
      0 < ℓ → 1 ≤ K → 0 ≤ aw → 1 ≤ Hx → 1 ≤ rx → 0 ≤ Ax →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let L := Metric.closedBall (0:Space) ℓ
      let X (z : SpaceTime) := ray.maps z.1 z.2
      WeightedSeedStateClass f T aw Rw budget →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
        (I ×ˢ (univ : Set Space)) →
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ Hx*weight n Ax rx) →
      ∀ E : P₂ →ₗᵢ[ℝ] Space,
        let Q (t : I) (y : Space) := (velocityJacobian X (t,y)).comp E.toContinuousLinearMap
        let G (t : I) (y : Space) := -(2:ℝ) •
          ((Ring.inverse (gramOperator (Q t y))).comp (Q t y).adjoint).comp
            ((velocityJacobian (fun z => f.v z.1 z.2) (flowLift X (t,y))).comp (Q t y))
        ∃ H B R A : ℝ, 1 ≤ H ∧ 1 ≤ B ∧ 1 ≤ R ∧ 0 ≤ A ∧
          Real.log H+Real.log B+Real.log R+A ≤
            C*(1+Real.log K+(Real.log Hx+Real.log rx+Ax)+budget) ∧
          (∀ (n : ℕ) (t : I) (y : L), ‖iteratedFDerivWithin ℝ n (Q t) L y‖ ≤ H*weight n A R) ∧
          ∀ (n : ℕ) (t : I) (y : L), ‖iteratedFDerivWithin ℝ n (G t) L y‖ ≤ B*weight n A R := by
  rcases lemma_3_4 with ⟨Cs,hCs,shift⟩
  let c := Cs*2^16
  let c₀ := Real.log 54+Real.log 6+6*c+2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc₀ : 0 ≤ c₀ := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 54)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)
    dsimp only [c₀]
    positivity
  refine ⟨c₀+22+6*c,by positivity,?_⟩
  intro μ S ℓ K aw Rw budget Hx rx Ax f ray hℓ hK haw hHx hrx hAx T I L X state smooth hMap E Q G
  have jets := state.physical_velocity_time_jets ray.time_pos smooth
  rcases jets with ⟨Hv,rv,Av,hHv,hrv,hAv,hVeloCost,hVelo⟩
  let H := Hx*Hv
  let r := rx*rv
  let a := Ax+Av
  let M := c*(1+a)
  let H₁ := H*r*Real.exp M
  let A := a+(1+a)
  let R := 6*K^2*H₁^2*r^2*Real.exp A
  let B := 54*K^2*H₁^3
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hHx hHv
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hrx hrv
  have ha : 0 ≤ a := add_nonneg hAx hAv
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hH₁ : 1 ≤ H₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH hr) (Real.one_le_exp hM)
  have hHH₁ : H ≤ H₁ :=
    (le_mul_of_one_le_right (zero_le_one.trans hH) hr).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hM))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)) (one_le_pow₀ hH₁)
  have hxH : Hx ≤ H := le_mul_of_one_le_right (zero_le_one.trans hHx) hHv
  have hvH : Hv ≤ H := le_mul_of_one_le_left (zero_le_one.trans hHv) hHx
  have hxr : rx ≤ r := le_mul_of_one_le_right (zero_le_one.trans hrx) hrv
  have hvr : rv ≤ r := le_mul_of_one_le_left (zero_le_one.trans hrv) hrx
  have enlargeX (n : ℕ) :
      Hx*weight n Ax rx ≤ H*weight n a r :=
    mul_le_mul hxH (weight_le_of_caps (zero_le_one.trans hrx) hxr (by dsimp only [a]; linarith) n)
      (by unfold weight; positivity) (zero_le_one.trans hH)
  have enlargeV (n : ℕ) :
      Hv*weight n Av rv ≤ H*weight n a r :=
    mul_le_mul hvH (weight_le_of_caps (zero_le_one.trans hrv) hvr (by dsimp only [a]; linarith) n)
      (by unfold weight; positivity) (zero_le_one.trans hH)
  have hShift (n : ℕ) : H*weight (n+1) a r ≤ H₁*weight n A r := by
    have h := (shift n 1 a 0 r 1 ha le_rfl hr zero_lt_one le_rfl).1
    have hPaid : weight (n+1) a r ≤ r*Real.exp M*weight n A r := by
      have hExp : Cs*(1+a)*(2:ℝ)^16 = M := by dsimp only [M,c]; ac_rfl
      simpa only [Nat.cast_one,one_add_one_eq_two,one_mul,pow_one,inv_one,one_pow,mul_one,
        add_zero,zero_mul,Real.exp_zero,hExp,A] using h
    exact (mul_le_mul_of_nonneg_left hPaid (zero_le_one.trans hH)).trans_eq (by dsimp only [H₁]; ring)
  have capX (n : ℕ) (hn : 0 < n) (t : I) x :
      ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ H*weight n a r :=
    (hMap n hn t x).trans (enlargeX n)
  have capJac (n : ℕ) (t : I) x :
      ‖iteratedFDeriv ℝ n (fun y => velocityJacobian (fun z => f.v z.1 z.2) (t,y)) x‖ ≤
        H₁*weight n A r := by
    have h : conjugatingWeight aw Rw x*‖iteratedFDeriv ℝ (n+1) (f.v t) x‖ ≤
        Hv*weight (n+1) Av rv := by
      simpa only [Fin.val_zero,iteratedDerivWithin_zero,weight,mul_assoc] using (hVelo 0 (n+1) t).2.2 x
    have hInv : 1 ≤ conjugatingWeight aw Rw x := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (f.v t)) x‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]
    exact (le_mul_of_one_le_left (norm_nonneg _) hInv).trans
      (h.trans ((enlargeV (n+1)).trans (hShift n)))
  have capQ (n : ℕ) (t : I) (y : L) :
      ‖iteratedFDerivWithin ℝ n (Q t) L y‖ ≤ H₁*weight n A r :=
    (ray.gramFrame_spatial_jets_le hℓ E t (fun j hj x => capX j hj t x) n y).trans (hShift n)
  have capG (t : I) : 1 ≤ R ∧ ∀ (n : ℕ) (y : L),
      ‖iteratedFDerivWithin ℝ n (G t) L y‖ ≤ B*weight n A R :=
    ray.gram_generator_spatial_jets_le hℓ hK hH₁ hA hr E t (fun n hn x =>
      (capX n hn t x).trans (mul_le_mul hHH₁
        (weight_le_of_caps (zero_le_one.trans hr) le_rfl (by dsimp only [A]; linarith) n)
        (by unfold weight; positivity) (zero_le_one.trans hH₁)))
      (fun n x => capJac n t x) (fun n y => capQ n t y)
  have hR : 1 ≤ R := (capG ⟨0,le_rfl,ray.time_pos.le⟩).1
  have hrR : r ≤ R := by
    have hFactor : 1 ≤ 6*K^2*H₁^2*r*Real.exp A :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK))
            (one_le_pow₀ hH₁)) hr) (Real.one_le_exp hA)
    exact (le_mul_of_one_le_right (zero_le_one.trans hr) hFactor).trans_eq (by dsimp only [R]; ring)
  refine ⟨H₁,B,R,A,hH₁,hB,hR,hA,?_,?_,fun n t y => (capG t).2 n y⟩
  · have hHexp : Real.log H₁ = Real.log H+Real.log r+M := by
      dsimp only [H₁]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
        Real.log_mul (zero_lt_one.trans_le hH).ne' (zero_lt_one.trans_le hr).ne']
    have hLog : Real.log H₁+Real.log B+Real.log R+A =
        c₀+4*Real.log K+6*Real.log H+8*Real.log r+(6*c+4)*a := by
      have hExpB : Real.log B = Real.log 54+2*Real.log K+3*Real.log H₁ := by
        dsimp only [B]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num : (54:ℝ) ≠ 0) (by positivity)]
        simp only [Real.log_pow,Nat.cast_ofNat]
      have hExpR : Real.log R = Real.log 6+2*Real.log K+2*Real.log H₁+2*Real.log r+A := by
        dsimp only [R]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
          Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num : (6:ℝ) ≠ 0) (by positivity)]
        simp only [Real.log_pow,Nat.cast_ofNat]
      rw [hExpB,hExpR,hHexp]
      dsimp only [c₀,M,A]
      ring
    let J := 1+Real.log K+Real.log H+Real.log r+a
    have hKlog := Real.log_nonneg hK
    have hHlog := Real.log_nonneg hH
    have hrlog := Real.log_nonneg hr
    have hJ : Real.log H₁+Real.log B+Real.log R+A ≤ (c₀+22+6*c)*J := by
      rw [hLog]
      dsimp only [J]
      have h₀ : 0 ≤ Real.log K+Real.log H+Real.log r+a := by positivity
      have h : 0 ≤ c₀*(Real.log K+Real.log H+Real.log r+a) := mul_nonneg hc₀ h₀
      have hk : 0 ≤ c*Real.log K := mul_nonneg hc.le hKlog
      have hh : 0 ≤ c*Real.log H := mul_nonneg hc.le hHlog
      have hr' : 0 ≤ c*Real.log r := mul_nonneg hc.le hrlog
      nlinarith only [h,hk,hh,hr',hc,hKlog,hHlog,hrlog,ha]
    apply hJ.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [J,H,r,a]
    rw [Real.log_mul (zero_lt_one.trans_le hHx).ne' (zero_lt_one.trans_le hHv).ne',
      Real.log_mul (zero_lt_one.trans_le hrx).ne' (zero_lt_one.trans_le hrv).ne']
    linarith only [hVeloCost]
  · intro n t y
    exact (capQ n t y).trans (mul_le_mul_of_nonneg_left
      (weight_le_of_caps (zero_le_one.trans hr) hrR le_rfl n) (zero_le_one.trans hH₁))

end ChaplyginBlowup.Seed
