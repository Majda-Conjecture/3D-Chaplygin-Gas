import ChaplyginBlowup.OuterSeedTransportedRayOrientation
import ChaplyginBlowup.SoundProfileHessian
import ChaplyginBlowup.SeedAngularPrimitiveGevrey

/-! Identify the rank-one Hessian in the sound component of the selected
finite phase expansion. The remainder consists of the angle-independent
second-profile correction and precisely the profiles of index at least three. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

set_option maxHeartbeats 1700000 in
theorem PreparedFiniteSeedHistory.actual_enthalpy_hessian_split
    {X τ μ speed A Q At Qt B R P r M Mt freq : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hx : 2 ≤ X) (hN : 2 ≤ N) (_ht : 0 < τ) (_hm : 0 < μ) (hf : 0 < freq)
    (t : Icc (0:ℝ) (τ/μ)) (x : Space) :
    let c (y : Space) := (w.ρ t y)⁻¹
    let phase (y : Space) := φ (t,y)
    let g := normalizedPrimitive period (profile (angularWidth X))
    let strength (y : Space) := ⟪m (t,y),fderiv ℝ (w.v t) y (a (t,y))⟫_ℝ
    let b (y : Space) := 2*strength y/(c y*‖m (t,y)‖^2)
    let cfin (y : Space) := ((w.v t y,c y)+
      ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,y))).snd
    let rest (y : Space) := (freq^2)⁻¹*((V 2 ((t,y),0)).snd-(P₂ ((t,y),0)).snd)+
      ∑ j ∈ Finset.Icc 3 N, (freq⁻¹)^j*(V j (phaseGraph freq φ (t,y))).snd
    let hess (f : Space → ℝ) := fderiv ℝ (gradient f) x
    let ent (f : Space → ℝ) (y : Space) := (1-(f y)^2)/2
    let δ := cfin-c
    (∀ y, δ y = (freq^2)⁻¹*(b y*scalarPhaseEval freq phase g y)+rest y) ∧
    ∃ E : Space →L[ℝ] Space,
      hess (ent cfin)-hess (ent c) =
        leadingPacketEnthalpyHessian (m (t,x)) (strength x) (deriv (profile (angularWidth X)) (freq*phase x))+E ∧
      ‖E‖ ≤ |c x| *(‖secondSoundProfileHessianRemainder freq b phase g x‖+‖hess rest‖)+
        |δ x| *‖hess cfin‖+‖gradient δ x‖*‖gradient c x‖+
        ‖gradient c x+gradient δ x‖*‖gradient δ x‖ := by
  intro c phase g strength b cfin rest hess ent δ
  let T := τ/μ
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have data := hist
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,dens,_⟩,_,_,_,sw,sφ,sm,sa,_,_,normal,_,_,sP,formula,mean,first,_,_,_,_,_,_,_,reg,_⟩ := data
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (h : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun y : Space => f (t,y)) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have here (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
  have cpos (y : Space) : 0 < c y := inv_pos.mpr ((by norm_num : (0:ℝ) < 1/2).trans_le (dens t y).1)
  have mne (y : Space) := (normal _ (here y)).2.1
  have hc := slice sw.snd
  have hφ := slice sφ
  have hv : ContDiff ℝ ∞ (w.v t) := slice sw.fst
  have hb : ContDiff ℝ ∞ b := ((contDiff_const.mul
    ((slice sm).inner ℝ ((hv.fderiv_right (by simp)).clm_apply (slice sa))))).div
      (hc.mul ((slice sm).norm_sq ℝ)) (fun y => mul_ne_zero (cpos y).ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr (mne y))))
  let Ω := S ×ˢ (univ : Set ℝ)
  have read {F : SoundProfile} (smooth : ContDiffOn ℝ ∞ F Ω) (p : Space → ℝ) (hp : ContDiff ℝ ∞ p) :
      ContDiff ℝ ∞ (fun y : Space => (F ((t,y),p y)).snd) :=
    contDiffOn_univ.mp (smooth.snd.comp (((contDiff_const.prodMk contDiff_id).prodMk hp).contDiffOn)
      (fun y _ => ⟨here y,mem_univ _⟩))
  have V2 := (reg 2 (Finset.mem_Icc.mpr ⟨by decide,hN⟩)).1
  have hr : ContDiff ℝ ∞ rest := (contDiff_const.mul
    ((read V2 _ contDiff_const).sub (read sP _ contDiff_const))).add
      (ContDiff.sum (fun j hj => contDiff_const.mul
        (read (reg j (Finset.mem_Icc.mpr ⟨by have h := (Finset.mem_Icc.mp hj).1; omega,(Finset.mem_Icc.mp hj).2⟩)).1
          _ (contDiff_const.mul hφ))))
  have seteq : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have out1 : (1:ℕ) ∉ insert 2 (Finset.Icc 3 N) := by simp
  have out2 : (2:ℕ) ∉ Finset.Icc 3 N := by simp
  have decomposition (y : Space) : δ y = (freq^2)⁻¹*(b y*scalarPhaseEval freq phase g y)+rest y := by
    let θ := freq*phase y
    have m2 := mean (t,y) θ
    have p2 := formula ((t,y),θ) ⟨here y,mem_univ _⟩
    change (P₂ ((t,y),θ)).snd = b y*g θ at p2
    have second : (V 2 ((t,y),θ)).snd = (V 2 ((t,y),0)).snd-(P₂ ((t,y),0)).snd+b y*g θ := by
      linarith only [m2,p2]
    change (((w.v t y,c y)+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j ((t,y),θ)).snd)-c y =
      (freq^2)⁻¹*(b y*g θ)+_
    rw [seteq,Finset.sum_insert out1,Finset.sum_insert out2]
    simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,first,second,pow_one,mul_zero,zero_add]
    dsimp only [rest,phaseGraph,θ,phase]
    rw [inv_pow]
    ring
  refine ⟨decomposition,?_⟩
  have nu : 0 < angularWidth X := inv_pos.mpr (pow_pos (zero_lt_two.trans_le hx) _)
  have nu1 : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hx))
  have fsm := profile_smooth nu nu1
  have derivG : deriv g = profile (angularWidth X) :=
    funext fun θ => (normalizedPrimitive_hasDerivAt period fsm.continuous θ).deriv
  have sg : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.mpr
    ⟨fun θ => (normalizedPrimitive_hasDerivAt period fsm.continuous θ).differentiableAt,derivG ▸ fsm⟩
  have grad : m (t,x) = gradient phase x := (normal _ (here x)).1
  have hlead : b x*scalarPhaseEval freq phase (deriv (deriv g)) x =
      2*strength x*deriv (profile (angularWidth X)) (freq*phase x)/(c x*‖gradient phase x‖^2) := by
    rw [derivG,← grad]
    dsimp only [b,scalarPhaseEval]
    ring
  obtain ⟨E,eq,bound⟩ := exists_enthalpyHessian_split_of_phase_profile hf hc hb hφ hr sg
    (cpos x).ne' (strength x) (deriv (profile (angularWidth X)) (freq*phase x)) hlead
  have deq : ((fun y => (freq^2)⁻¹*(b y*scalarPhaseEval freq phase g y))+rest) = δ :=
    funext fun y => (decomposition y).symm
  have sum : c+δ = cfin := by funext y; dsimp only [δ,Pi.add_apply,Pi.sub_apply]; abel
  refine ⟨E,?_,?_⟩
  · rw [deq,sum,← grad] at eq
    exact eq
  · rw [deq,sum] at bound
    exact bound

set_option maxHeartbeats 1500000 in
/-- On the actual short physical slab, the signed leading contribution is
small even when the positive angular slope is large. -/
theorem PreparedFiniteSeedHistory.actual_enthalpy_hessian_quadratic_upper
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧ ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ τ₀ →
    0 < μ → μ ≤ 1 → 0 < freq → ∀ {N : ℕ}, 2 ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ}
      {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
    let c (y : Space) := (w.ρ t y)⁻¹
    let phase (y : Space) := φ (t,y)
    let g := normalizedPrimitive period (profile (angularWidth X))
    let strength (y : Space) := ⟪m (t,y),fderiv ℝ (w.v t) y (a (t,y))⟫_ℝ
    let b (y : Space) := 2*strength y/(c y*‖m (t,y)‖^2)
    let cfin (y : Space) := ((w.v t y,c y)+
      ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,y))).snd
    let rest (y : Space) := (freq^2)⁻¹*((V 2 ((t,y),0)).snd-(P₂ ((t,y),0)).snd)+
      ∑ j ∈ Finset.Icc 3 N, (freq⁻¹)^j*(V j (phaseGraph freq φ (t,y))).snd
    let hess (f : Space → ℝ) := fderiv ℝ (gradient f) x
    let ent (f : Space → ℝ) (y : Space) := (1-(f y)^2)/2
    let δ := cfin-c
    let error := |c x| *(‖secondSoundProfileHessianRemainder freq b phase g x‖+‖hess rest‖)+
      |δ x| *‖hess cfin‖+‖gradient δ x‖*‖gradient c x‖+‖gradient c x+gradient δ x‖*‖gradient δ x‖
    ∀ e : Space, ⟪(hess (ent cfin)-hess (ent c)) e,e⟫_ℝ ≤
      (2*C*μ^2*(X^10)⁻¹+error)*‖e‖^2 := by
  obtain ⟨τ₀,C,posτ,posC,ray⟩ := PreparedFiniteSeedHistory.transported_ray_strength_on_short_slab
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  refine ⟨τ₀,C,posτ,posC,?_⟩
  intro X τ μ freq hx ht short hm hu hf N hN w φ m a P₂ V K hist t x c phase g strength b cfin rest hess ent δ error e
  obtain ⟨_,E,eq,bound⟩ := hist.actual_enthalpy_hessian_split hx hN ht hm hf t x
  have lead := (ray hx ht short hm hu hN hist t t.property x).2.2 (freq*phase x) e
  have remainder : ⟪E e,e⟫_ℝ ≤ error*‖e‖^2 := calc
    _ ≤ |⟪E e,e⟫_ℝ| := le_abs_self _
    _ ≤ ‖E e‖*‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ (error*‖e‖)*‖e‖ := mul_le_mul_of_nonneg_right (E.le_of_opNorm_le bound e) (norm_nonneg _)
    _ = _ := by ring
  change hess (ent cfin)-hess (ent c) = _ at eq
  rw [eq,add_apply,inner_add_left,add_mul]
  exact add_le_add lead remainder

end ChaplyginBlowup.Seed
