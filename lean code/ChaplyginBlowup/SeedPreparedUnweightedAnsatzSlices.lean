import ChaplyginBlowup.SeedBackgroundPerturbationPhysicalSlices
import ChaplyginBlowup.SeedScaledTimeOnClosedSlices
import ChaplyginBlowup.SeedPeriodicSourceSliceSum

/-! All spatial and angular words of the actual finite ansatz minus the
rest state. The background contributes only at zero angular order. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem constant_angle_state {T A R : ℝ} (ht : 0 < T) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (F : SpaceTime → SoundState) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d := List.replicate i ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ F S →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d F (t,x)) A R →
    SpatialGevreyL2 (profileTimeAngleSlice T (fun y => F y.1) t i j θ) (if j=0 then A else 0) R := by
  intro S d smooth raw
  by_cases zero : j=0
  · subst j
    exact raw
  let Ω := S ×ˢ (univ : Set ℝ)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let O : SoundState →L[ℝ] SoundState := 0
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have smoothF : ContDiffOn ℝ ∞ (fun y : SpaceTime × ℝ => F y.1) Ω :=
    smooth.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have eq : EqOn (fun z => orderedDerivativeWithin Ω α (fun y => F y.1) (z,θ)) (O ∘ F) S := by
    intro z hz
    change orderedDerivativeWithin Ω α (fun y => F y.1) (z,θ) = 0
    rw [closedProfile_angleJet_eq_iteratedDeriv hs smoothF j hz θ]
    change iteratedDeriv j (fun _ : ℝ => F z) θ = 0
    rw [iteratedDeriv_const,if_neg zero]
  have read : profileTimeAngleSlice T (fun y => F y.1) t i j θ =
      O ∘ (fun x : Space => orderedDerivativeWithin S d F (t,x)) := by
    funext x
    have hx : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    exact (orderedDerivativeWithin_congr_eqOn eq d hx).trans (orderedDerivativeWithin_map hs smooth O d hx)
  have slice : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S d F (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs smooth d).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ (x:Space)⟩))
  rw [read,if_neg zero]
  simpa only [O,norm_zero,zero_mul,Function.comp_def,id_eq] using raw.postcomp slice O

theorem PreparedFiniteSeedHistory.unweighted_ansatz_slices (N b q : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ freq : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → 1 ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let J := Finset.Icc 1 N
    (∀ j ∈ J, CompletedProfileMixedGrades T X μ b q (V j)) →
    ClosedProfileSliceBounds T (X^p) b (fun y => (W y.1+∑ k ∈ J, (freq⁻¹)^k • V k y)-((0,1):SoundState)) := by
  obtain ⟨H,R₀,hH,hR₀,background⟩ := PreparedFiniteSeedHistory.background_perturbation_time_slices b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let J := Finset.Icc 1 N
  let c := ‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖
  let D (X : ℝ) := 4*X^q
  let cost (X : ℝ) := H+(J.card:ℝ)*(c*X^q)
  have poly := HasSeedScalePowerBound.coordinate.pow q
  have pc : HasSeedScalePowerBound cost := (HasSeedScalePowerBound.const H).add
    ((HasSeedScalePowerBound.const _).mul ((HasSeedScalePowerBound.const _).mul poly))
  obtain ⟨p,gate⟩ := pc.max (((HasSeedScalePowerBound.const 4).mul poly).max (HasSeedScalePowerBound.const R₀))
  refine ⟨p,?_⟩
  intro X hx τ μ freq hτ hμ unit hf w φ m a P₂ V K data T W I grades t i hi j θ
  have ht : 0 < T := div_pos hτ hμ
  have hx₀ := zero_le_two.trans hx
  have cap := (le_abs_self _).trans (gate X hx)
  change max (cost X) (max (D X) R₀) ≤ X^p at cap
  obtain ⟨money,rad⟩ := max_le_iff.mp cap
  obtain ⟨dr,br⟩ := max_le_iff.mp rad
  let Z := X^q
  let D' := X^p
  let Vj := D'^j*(j.factorial:ℝ)^2
  have z₀ : 0 ≤ Z := pow_nonneg hx₀ _
  have d₀ : 0 ≤ D X := mul_nonneg (by norm_num) z₀
  have dp : 0 ≤ D' := pow_nonneg hx₀ _
  have vp : 0 ≤ Vj := mul_nonneg (pow_nonneg dp _) (sq_nonneg _)
  have cp : 0 ≤ c := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have backgroundJet := background hτ hμ unit data t i hi
  obtain ⟨_,_,_,_,_,_,sw,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := data
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let F (y : SpaceTime × ℝ) := W y.1-((0,1):SoundState)
  have sw₀ : ContDiffOn ℝ ∞ (fun z => W z-((0,1):SoundState)) S := sw.sub contDiffOn_const
  have sf : ContDiffOn ℝ ∞ F Ω := sw₀.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have constGrade := constant_angle_state ht t i j θ (fun z => W z-((0,1):SoundState)) sw₀
    (spatialGevreyL2_mono (mul_nonneg hH.le (pow_nonneg hμ.le _)) hR₀.le
      (mul_le_of_le_one_right hH.le (pow_le_one₀ hμ.le unit)) br backgroundJet)
  have base : SpatialGevreyL2 (profileTimeAngleSlice T F t i j θ) (H*Vj) D' := by
    apply spatialGevreyL2_mono _ dp _ le_rfl constGrade
    · split <;> positivity
    · by_cases z : j=0
      · subst j
        simp [Vj]
      · simpa only [if_neg z] using mul_nonneg hH.le vp
  let op (k : ℕ) := (freq⁻¹)^k • ContinuousLinearMap.id ℝ SoundState
  let U (k : ℕ) := op k ∘ V k
  have rf := inv_nonneg.mpr (zero_le_one.trans hf)
  have small (k : ℕ) : ‖op k‖ ≤ 1 := by
    simpa only [op,norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg (pow_nonneg rf _)] using
      (pow_le_one₀ rf (inv_le_one_of_one_le₀ hf) (n := k))
  have su (k : ℕ) (hk : k ∈ J) : ContDiffOn ℝ ∞ (U k) Ω := (op k).contDiff.comp_contDiffOn (reg k hk).1
  have homogeneous (k : ℕ) (hk : k ∈ J) :
      SpatialGevreyL2 (profileTimeAngleSlice T (U k) t i j θ) ((c*Z)*Vj) D' := by
    have source := ((grades k hk).fixed_angle_state ht hx₀ hμ.le unit t i hi j θ (reg k hk).1).1
    obtain ⟨smooth,eq⟩ := profileTimeAngleSlice_map ht t i j θ (V k) (op k) (reg k hk).1
    change SpatialGevreyL2 (profileTimeAngleSlice T (op k ∘ V k) t i j θ) _ _
    rw [eq]
    let B₀ := c*(μ*Z*(D X)^j*(j.factorial:ℝ)^2)
    have qb : 0 ≤ B₀ := by dsimp only [B₀]; positivity
    have price : B₀ ≤ (c*Z)*Vj := calc
      _ = (c*(μ*Z))*((D X)^j*(j.factorial:ℝ)^2) := by dsimp only [B₀]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left z₀ unit) cp)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀ dr j) (sq_nonneg _))
        (mul_nonneg (pow_nonneg d₀ _) (sq_nonneg _)) (mul_nonneg cp z₀)
    exact spatialGevreyL2_mono (mul_nonneg (norm_nonneg _) qb) d₀
      ((mul_le_of_le_one_left qb (small k)).trans price) dr (source.postcomp smooth (op k))
  let G (y : SpaceTime × ℝ) := ∑ k ∈ J, U k y
  have summed := profileTimeAngleSlice_finset_sum ht J U (fun _ => (c*Z)*Vj) t i j θ su homogeneous
  have joint := (closed_profile_mixed_add_sub ht t (List.replicate i ((1,0):SpaceTime))
    (List.replicate j ((0,1):SpaceTime × ℝ)) θ F G sf (ContDiffOn.sum su) base summed).1
  have reorder : (fun y => (W y.1+∑ k ∈ I, (freq⁻¹)^k • V k y)-((0,1):SoundState)) = fun y => F y+G y := by
    funext y
    change (W y.1+∑ k ∈ J, (freq⁻¹)^k • V k y)-((0,1):SoundState) =
      (W y.1-((0,1):SoundState))+∑ k ∈ J, (freq⁻¹)^k • V k y
    abel
  rw [reorder]
  have amount : H*Vj+(∑ _k ∈ J, (c*Z)*Vj) ≤ D'*Vj := calc
    _ = cost X*Vj := by simp only [Finset.sum_const,nsmul_eq_mul,cost,Z]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right money vp
  exact spatialGevreyL2_mono (add_nonneg (mul_nonneg hH.le vp)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg cp z₀) vp)) dp amount le_rfl joint

end ChaplyginBlowup.Seed
