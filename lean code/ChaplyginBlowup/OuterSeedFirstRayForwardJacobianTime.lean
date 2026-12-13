import ChaplyginBlowup.OuterSeedFirstRaySecondNormal
import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.DerivativeWeightComposition

/-! The actual forward Jacobian on the first ray through its second
closed time grade. The time rates come from the same particle ODE. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

local notation "Op" => Space →L[ℝ] Space

/-- The first two time derivatives of the original forward map evaluate
the Eulerian velocity and material acceleration along that map. -/
theorem FirstOuterRayPhysicalFlow.forward_time_slices
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := ray.maps z.1 z.2
    let dt (z : SpaceTime) := fderivWithin ℝ v slab z (1,0)
    let acc (z : SpaceTime) := dt z+velocityJacobian v z (v z)
    ∀ (t : I),
      profileSlabTimeSlice T X 1 t = (fun x => v (t,x)) ∘ ray.maps t ∧
      profileSlabTimeSlice T X 2 t = (fun x => acc (t,x)) ∘ ray.maps t := by
  intro T I slab X dt acc t
  have hI := uniqueDiffOn_Icc ray.time_pos
  have first (t : I) (y : Space) :
      derivWithin (fun s => X (s,y)) I t = v (t,X (t,y)) :=
    (ray.regular.path_rate t y).derivWithin (hI t t.property)
  constructor
  · funext y
    change iteratedDerivWithin 1 (fun s => X (s,y)) I t = _
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_zero]
    exact first t y
  · funext y
    let z : SpaceTime := (t,X (t,y))
    have hz : z ∈ slab := ⟨t.property,mem_univ _⟩
    have hPath : HasDerivWithinAt (fun s => (s,X (s,y))) (1,v z) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (ray.regular.path_rate t y)
    have hMap : MapsTo (fun s => (s,X (s,y))) I slab := fun _ hs => ⟨hs,mem_univ _⟩
    have h := ((ray.smooth_velocity.differentiableOn (by simp)) z hz).hasFDerivWithinAt.comp_hasDerivWithinAt
      (t:ℝ) hPath hMap
    have hSpace := fderiv_spaceSlice (ray.smooth_velocity.differentiableOn (by simp)) hz.1 z.2
    have hRead : fderivWithin ℝ v slab z (1,v z) = acc z := by
      have hd : ((1:ℝ),v z) = (1,0)+(0,v z) := by simp
      have he : fderivWithin ℝ v slab z (0,v z) = velocityJacobian v z (v z) :=
        (congrArg (fun J : Op => J (v z)) hSpace).symm
      rw [hd,map_add,he]
    rw [hRead] at h
    change iteratedDerivWithin 2 (fun s => X (s,y)) I t = acc z
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_one]
    have h1 : EqOn (derivWithin (fun s => X (s,y)) I) (fun s => v (s,X (s,y))) I :=
      fun s hs => first ⟨s,hs⟩ y
    exact ((h.congr (fun s hs => h1 hs) (h1 t.property)).derivWithin (hI t t.property))

set_option maxHeartbeats 14500000 in
/-- Convert actual spatial flow bounds and the first two Eulerian
velocity grades into a uniform logarithmic budget for the forward
Jacobian's closed time tensors. -/
theorem exists_first_ray_forwardJacobian_total_jets :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ S ℓ K H r A : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v),
        1 ≤ H → 1 ≤ r → 0 ≤ A →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := ray.maps z.1 z.2
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ H*weight n A r) →
      (∀ j ≤ 1, ∀ n (t : I) x,
        ‖iteratedFDeriv ℝ n (profileSlabTimeSlice T v j t) x‖ ≤ H*weight (n+j) A r) →
      ∃ H' r' A' : ℝ, 1 ≤ H' ∧ 1 ≤ r' ∧ 0 ≤ A' ∧
        Real.log H'+Real.log r'+A' ≤ C*(1+Real.log H+Real.log r+A) ∧
        ProfileTotalJetBound T (velocityJacobian X) 2 0 A' r' (fun _ => H') := by
  have shiftTheorem := lemma_3_4
  rcases shiftTheorem with ⟨Cs,hCs,shift⟩
  let c := Cs*(2:ℝ)^16
  let C := Real.log 4+2*Real.log 3+3*c+13
  have hc : 0 < c := by dsimp only [c]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K H r A v ray hH hr hA T I slab X hX hV
  have hT := ray.time_pos
  let A₁ := A+(1+A)
  let A₂ := A₁+(1+A₁)
  let L := r*Real.exp (c*(1+A))
  let r' := r*(H*r+2)*Real.exp A₁
  let D := 4*H^2*L
  let H' := D*(r'*Real.exp (c*(1+A₁)))
  let dt (z : SpaceTime) := fderivWithin ℝ v slab z (1,0)
  let acc (z : SpaceTime) := dt z+velocityJacobian v z (v z)
  let act : Op →L[ℝ] Space →L[ℝ] Space := (ContinuousLinearMap.apply ℝ Space).flip
  have hAct : ‖act‖ ≤ 1 := by
    apply act.opNorm_le_bound zero_le_one
    intro J
    change ‖J‖ ≤ 1*‖J‖
    rw [one_mul]
  have hH₀ := zero_le_one.trans hH
  have hr₀ := zero_le_one.trans hr
  have hA01 : A ≤ A₁ := le_add_of_nonneg_right (by positivity)
  have hA12 : A₁ ≤ A₂ := le_add_of_nonneg_right (by dsimp only [A₁]; positivity)
  have hA₁ := hA.trans hA01
  have hA₂ := hA₁.trans hA12
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hr (Real.one_le_exp (by positivity))
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hH)) hL
  have hDH : H ≤ D := (le_self_pow₀ hH (by decide : (2:ℕ) ≠ 0)).trans (by
    dsimp only [D]
    have h := le_mul_of_one_le_right (sq_nonneg H) hL
    linarith only [h,sq_nonneg H])
  have hrr' : r ≤ r' := by
    dsimp only [r']
    rw [mul_assoc]
    apply le_mul_of_one_le_right hr₀
    exact one_le_mul_of_one_le_of_one_le
      (by linarith only [mul_nonneg hH₀ hr₀]) (Real.one_le_exp hA₁)
  have hr' := hr.trans hrr'
  have hH' : 1 ≤ H' := one_le_mul_of_one_le_of_one_le hD
    (one_le_mul_of_one_le_of_one_le hr' (Real.one_le_exp (by positivity)))
  have pay (n : ℕ) {a q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) :
      weight (n+1) a q ≤ (q*Real.exp (c*(1+a)))*weight n (a+(1+a)) q := by
    have h := (shift n 1 a 0 q 1 ha le_rfl hq zero_lt_one le_rfl).1
    have hExp : Cs*(1+a)*(2:ℝ)^16 = c*(1+a) := by dsimp only [c]; ring
    simpa only [Nat.cast_one,one_add_one_eq_two,one_mul,pow_one,inv_one,one_pow,mul_one,
      add_zero,zero_mul,Real.exp_zero,hExp] using h
  have raise (n : ℕ) : weight n A r ≤ weight n A₁ r := by unfold weight; gcongr
  have raw (t : I) (j : ℕ) (hj : j ≤ 2) {n : ℕ} (hn : 0 < n) (x : Space) :
      ‖iteratedFDeriv ℝ n (profileSlabTimeSlice T X j t) x‖ ≤ D*weight n A₁ r' := by
    have up (n : ℕ) : H*weight n A r ≤ D*weight n A₁ r' := by
      unfold weight
      have := hH₀.trans hDH
      have := hr₀.trans hrr'
      gcongr
    have hFlow := ray.forward_time_slices t
    let W := fun y : Space => v (t,y)
    let F := fderiv ℝ W
    let Q := fun y : Space => dt (t,y)
    let g := fun y : Space => acc (t,y)
    have hWId : profileSlabTimeSlice T v 0 t = W := by
      funext y
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,W]
    have hQId : profileSlabTimeSlice T v 1 t = Q :=
      funext fun y => (orderedDerivativeWithin_slab_timeSlice hT ray.smooth_velocity 1 t y).symm
    have hW : ContDiff ℝ ∞ W := hWId ▸ profileSlabTimeSlice_contDiff hT ray.smooth_velocity 0 t
    have hQ : ContDiff ℝ ∞ Q := hQId ▸ profileSlabTimeSlice_contDiff hT ray.smooth_velocity 1 t
    have hF : ContDiff ℝ ∞ F := hW.fderiv_right (by simp)
    have hg : ContDiff ℝ ∞ g := hQ.add (hF.clm_apply hW)
    have W₀ (n : ℕ) (y : Space) : ‖iteratedFDeriv ℝ n W y‖ ≤ H*weight n A r := by
      simpa only [hWId,Nat.add_zero] using hV 0 (by decide) n t y
    have Q₀ (n : ℕ) (y : Space) : ‖iteratedFDeriv ℝ n Q y‖ ≤ H*weight (n+1) A r := by
      rw [← hQId]
      exact hV 1 le_rfl n t y
    have F₀ (n : ℕ) (y : Space) : ‖iteratedFDeriv ℝ n F y‖ ≤ H*L*weight n A₁ r := by
      dsimp only [F]
      rw [norm_iteratedFDeriv_fderiv]
      exact (W₀ (n+1) y).trans ((mul_le_mul_of_nonneg_left (pay n hA hr) hH₀).trans_eq (by ring))
    have g₀ (n : ℕ) (y : Space) : ‖iteratedFDeriv ℝ n g y‖ ≤ D*weight n A₁ r := by
      change ‖iteratedFDeriv ℝ n (Q+(fun y => (act ∘ F) y (W y))) y‖ ≤ _
      let hn' := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
      rw [iteratedFDeriv_add_apply ((hQ.of_le hn').contDiffAt)
        (((act.contDiff.comp hF).clm_apply hW).of_le hn').contDiffAt]
      have hProd := norm_iteratedFDerivWithin_bilinear_le_weight act hAct (mem_univ y) uniqueDiffOn_univ
        hF.contDiffOn hW.contDiffOn hA₁ hr₀ hr₀ (mul_nonneg hH₀ (zero_le_one.trans hL)) hH₀
        (fun k => by simpa only [iteratedFDerivWithin_univ] using F₀ k y)
        (fun k => by
          simpa only [iteratedFDerivWithin_univ] using (W₀ k y).trans (mul_le_mul_of_nonneg_left (raise k) hH₀)) n
      simp only [iteratedFDerivWithin_univ,max_self] at hProd
      have hQt := (Q₀ n y).trans (mul_le_mul_of_nonneg_left (pay n hA hr) hH₀)
      refine (norm_add_le _ _).trans ((add_le_add hQt hProd).trans ?_)
      dsimp only [D,L] at ⊢
      have ht : 0 ≤ weight n A₁ r := by unfold weight; positivity
      have hHL : H*L ≤ H^2*L := mul_le_mul_of_nonneg_right
        (le_self_pow₀ hH (by decide : (2:ℕ) ≠ 0)) (zero_le_one.trans hL)
      calc
        _ = (H*L+3*(H*L)*H)*weight n A₁ r := by dsimp only [L]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ ht
          dsimp only [L,D]
          nlinarith only [hHL]
    have hXs : ContDiff ℝ ∞ (ray.maps t : Space → Space) :=
      profileSlabTimeSlice_contDiff hT ray.smooth_forward 0 t
    have compose {g : Space → Space} (hG : ContDiff ℝ ∞ g)
        (hBound : ∀ n y, ‖iteratedFDeriv ℝ n g y‖ ≤ D*weight n A₁ r) :
        ‖iteratedFDeriv ℝ n (g ∘ ray.maps t) x‖ ≤ D*weight n A₁ r' := by
      have h := norm_iteratedFDerivWithin_comp_le_weight (mem_univ x) uniqueDiffOn_univ uniqueDiffOn_univ
        (fun _ _ => mem_univ _) hXs.contDiffOn hG.contDiffOn hA₁ (zero_le_one.trans hD) hH₀ hr₀ hr₀
        (fun m => by simpa only [iteratedFDerivWithin_univ] using hBound m (ray.maps t x))
        (fun m hm => by simpa only [iteratedFDerivWithin_univ] using
          (hX m hm t x).trans (mul_le_mul_of_nonneg_left (raise m) hH₀)) n
      simpa only [iteratedFDerivWithin_univ,r'] using h
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact (hX n hn t x).trans (up n)
    · rw [hFlow.1]
      exact compose hW (fun m y => (W₀ m y).trans (mul_le_mul hDH (raise m)
        (by unfold weight; positivity) (zero_le_one.trans hD)))
    · rw [hFlow.2]
      exact compose hg g₀
  refine ⟨H',r',A₂,hH',hr',hA₂,?_,?_⟩
  · have hRlog : Real.log r' ≤ Real.log 3+Real.log H+2*Real.log r+A₁ := by
      have hp : 1 ≤ H*r := one_le_mul_of_one_le_of_one_le hH hr
      have hb : Real.log (H*r+2) ≤ Real.log (3*(H*r)) :=
        Real.log_le_log (by positivity) (by linarith only [hp])
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity)] at hb
      dsimp only [r']
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp]
      linarith only [hb]
    have hDlog : Real.log D = Real.log 4+2*Real.log H+Real.log r+c*(1+A) := by
      dsimp only [D,L]
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,
        Real.log_mul (by positivity) (by positivity),Real.log_exp]
      ring
    have hHout : Real.log H' = Real.log D+Real.log r'+c*(1+A₁) := by
      change Real.log (D*(r'*Real.exp (c*(1+A₁)))) = _
      calc
        _ = Real.log D+Real.log (r'*Real.exp (c*(1+A₁))) := Real.log_mul (by positivity) (by positivity)
        _ = _ := by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,add_assoc]
    rw [hHout,hDlog]
    have hHlog := Real.log_nonneg hH
    have hrlog := Real.log_nonneg hr
    have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    dsimp only [C,A₂,A₁] at *
    nlinarith only [hRlog,hHlog,hrlog,hA,h3,h4,hc,
      mul_nonneg h3 (add_nonneg hHlog (add_nonneg hrlog hA)),
      mul_nonneg h4 (add_nonneg hHlog (add_nonneg hrlog hA)),
      mul_nonneg hc.le (add_nonneg hHlog hrlog)]
  · intro t j hj x n
    have hComm := spatialJacobian_time_jet hT X ray.smooth_forward
    have hTime (y : Space) :
        profileSlabTimeSlice T (velocityJacobian X) j t y = fderiv ℝ (profileSlabTimeSlice T X j t) y := by
      have he : profileSlabTimeSlice T (velocityJacobian X) j t y =
          orderedDerivativeWithin slab (List.replicate j ((1,0):SpaceTime)) (velocityJacobian X) (t,y) :=
        (orderedDerivativeWithin_slab_timeSlice hT hComm.1 j t y).symm
      have hE := hComm.2 j (show ((t:ℝ),y) ∈ slab from ⟨t.property,mem_univ _⟩)
      change (orderedDerivativeWithin slab (List.replicate j ((1,0):SpaceTime))
        (velocityJacobian X)) (t,y) = _ at hE
      rw [he,hE]
      change fderiv ℝ (fun w => orderedDerivativeWithin slab
        (List.replicate j ((1,0):SpaceTime)) X (t,w)) y = _
      rw [show (fun w => orderedDerivativeWithin slab (List.replicate j ((1,0):SpaceTime)) X (t,w)) =
        profileSlabTimeSlice T X j t from
          funext fun w => orderedDerivativeWithin_slab_timeSlice hT ray.smooth_forward j t w]
    rw [funext hTime,norm_iteratedFDeriv_fderiv]
    refine (raw t j hj (Nat.succ_pos n) x).trans ?_
    rw [Nat.add_zero]
    exact ((mul_le_mul_of_nonneg_left (pay n hA₁ hr') (zero_le_one.trans hD)).trans_eq
      (by dsimp only [H']; ring)).trans
      (mul_le_mul_of_nonneg_left (weight_mono_order hA₂ hr' (Nat.le_add_right _ _)) (zero_le_one.trans hH'))

end ChaplyginBlowup.Seed
