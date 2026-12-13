import ChaplyginBlowup.SeedScalarMaterialMixedGrade
import ChaplyginBlowup.SeedScalarRemainderCoefficientGrades
import ChaplyginBlowup.SeedClosedMixedSliceSum
import ChaplyginBlowup.SeedSecondLongitudinalSoundIdentity

/-! The most expensive term in the scalar remainder is c div u. It has
one Mach power at time order zero and two at positive time order. The
angle factor is part of the field size B and occurs once in each term. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def longitudinalScalarCost (i : ℕ) (R A : ℝ) : ℝ :=
  let L := ∑ k : Fin 3, ‖(lsmul ℝ ℝ (E := ℝ)).comp (EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
  let J := ∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
  let ev := ‖ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)‖
  let sm := ‖lsmul ℝ ℝ (E := ℝ)‖
  1+(2:ℝ)^i*A*(L*(4*R)+2*ev+2*sm*J*(4*R)+sm)

theorem longitudinalScalarCost_nonneg {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (i : ℕ) :
    0 ≤ longitudinalScalarCost i R A := by
  dsimp only [longitudinalScalarCost]
  positivity

theorem longitudinalScalarCost_mono {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) {i b : ℕ} (hi : i ≤ b) :
    longitudinalScalarCost i R A ≤ longitudinalScalarCost b R A := by
  dsimp only [longitudinalScalarCost]
  gcongr
  norm_num

set_option maxHeartbeats 2500000 in
theorem longitudinal_scalar_mixed_from_physical_fields {T R A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (u κ : SpaceTime × ℝ → Space) (σ F : SpaceTime × ℝ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let e (k : ℕ) : ℕ := if k=0 then 0 else 1
    let g (z : SpaceTime) := fderiv ℝ (fun x => c (z.1,x)) z.2
    let D (y : SpaceTime × ℝ) := fderivWithin ℝ (fun z => σ (z,y.2)) S y.1 (1,v y.1)
    let div (w : SpaceTime × ℝ → Space) (y : SpaceTime × ℝ) := spatialDivergence (fun z => w (z,y.2)) y.1
    let read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (f : SpaceTime × ℝ → E) (x : Space) :=
      orderedDerivativeWithin S (d k) (fun z => orderedDerivativeWithin Ω α f (z,θ)) (t,x)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ κ Ω →
    ContDiffOn ℝ ∞ σ Ω →
    (∀ y ∈ Ω, F y = D y+g y.1 (u y)-c y.1*div u y-spatialDivergence v y.1*σ y+
      (g y.1 (κ y)-c y.1*div κ y)) →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) (A*μ) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) c (t,x)) (A*μ^(e k)) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) g (t,x)) (A*μ^(e k)) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (spatialDivergence v) (t,x)) (A*μ^(e k)) R) →
    (∀ k ≤ i, SpatialGevreyL2 (read k u) (B*μ^(1+e k)) R ∧ SpatialGevreyL2 (read k κ) (B*μ^(1+e k)) R) →
    (∀ k ≤ i+1, SpatialGevreyL2 (read k σ) (B*μ^2) R) →
    SpatialGevreyL2 (read i F) ((longitudinalScalarCost i R A*B)*μ^(1+e i)) (8*R) := by
  intro S Ω d α e g D div read sv sc su sk ss formula geom vel scalar
  let L := ∑ k : Fin 3, ‖(lsmul ℝ ℝ (E := ℝ)).comp (EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
  let J := ∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
  let kd := B+(2:ℝ)^i*L*A*(4*R*B)
  let kg := (2:ℝ)^i*(‖ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)‖*A*B)
  let kv := (2:ℝ)^i*(‖lsmul ℝ ℝ (E := ℝ)‖*A*(J*(4*R*B)))
  let ks := (2:ℝ)^i*(‖lsmul ℝ ℝ (E := ℝ)‖*A*B)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (sf : ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (fun y : SpaceTime × ℝ => f y.1) Ω :=
    sf.comp contDiff_fst.contDiffOn (fun _ hy => hy.1)
  have sj : ContDiffOn ℝ ∞ g S := (spatialJacobian_time_jet hT c sc).1
  have sdv := (spatialDivergence_closed_time_grade hT v sv).1
  let grad (f : SpaceTime × ℝ → Space) (y : SpaceTime × ℝ) := g y.1 (f y)
  let cd (f : SpaceTime × ℝ → Space) (y : SpaceTime × ℝ) := c y.1*div f y
  let ds (y : SpaceTime × ℝ) := spatialDivergence v y.1*σ y
  let gain (k : ℕ) := μ^(1+e k)
  have pos (k : ℕ) : 0 ≤ gain k := pow_nonneg hμ _
  have weak (k : ℕ) : μ^2 ≤ gain k := pow_le_pow_of_le_one hμ hu (by dsimp only [e]; split <;> decide)
  have sgrad {f : SpaceTime × ℝ → Space} (sf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (grad f) Ω := (lift sj).clm_apply sf
  have scd {f : SpaceTime × ℝ → Space} (sf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (cd f) Ω :=
    (lift sc).mul (profile_divergence_angular_word hT j θ sf).1
  have sD := closed_profile_material_contDiffOn hT v σ sv ss
  have sds : ContDiffOn ℝ ∞ ds Ω := (lift sdv).mul ss
  have rad : 2*R ≤ 8*R := by linarith only [hR]
  have field {f : SpaceTime × ℝ → Space} (sf : ContDiffOn ℝ ∞ f Ω)
      (gf : ∀ k ≤ i, SpatialGevreyL2 (read k f) (B*gain k) R) :
      SpatialGevreyL2 (read i (grad f)) (kg*gain i) (8*R) ∧
      SpatialGevreyL2 (read i (cd f)) (kv*gain i) (8*R) := by
    have gg := profile_coefficient_mixed_time_grade (ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ))
      hT hR hA hB hμ hu 0 1 i j t θ g f sj sf
      (fun k hk => by simpa only [Nat.zero_add] using (geom k hk).2.2.1) gf
    have divgrade := profile_sound_times_divergence_mixed hT hR hA hB hμ hu t i j θ c f sc sf
      (fun k hk => (geom k hk).2.1) gf
    refine ⟨?_,divgrade⟩
    apply spatialGevreyL2_mono (by dsimp only [kg,gain]; positivity) (by positivity) le_rfl rad
    simpa only [read, kg, gain, e, grad, α, d, Ω, S, ContinuousLinearMap.id_apply, Nat.zero_add] using gg
  obtain ⟨gu,du⟩ := field su (fun k hk => (vel k hk).1)
  obtain ⟨gκ,dκ⟩ := field sk (fun k hk => (vel k hk).2)
  have gds := profile_coefficient_mixed_time_grade (lsmul ℝ ℝ (E := ℝ)) hT hR hA hB hμ hu 0 1 i j
    t θ (spatialDivergence v) σ sdv ss (fun k hk => by simpa only [Nat.zero_add] using (geom k hk).2.2.2)
    (fun k hk => spatialGevreyL2_mono (mul_nonneg hB (sq_nonneg μ)) hR
      (mul_le_mul_of_nonneg_left (weak k) hB) le_rfl (scalar k (by omega)))
  have dsgrade : SpatialGevreyL2 (read i ds) (ks*gain i) (8*R) := by
    apply spatialGevreyL2_mono (by dsimp only [ks,gain]; positivity) (by positivity) le_rfl rad
    simpa only [read, ks, gain, e, ds, α, d, Ω, S, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Nat.zero_add] using gds
  have mat := closed_profile_material_mixed_grade hT hR hA (mul_nonneg hB (sq_nonneg μ)) (mul_nonneg hB (sq_nonneg μ))
    t i j θ v σ sv ss (fun k hk => spatialGevreySup_mono (mul_nonneg hA hμ) hR
      (mul_le_of_le_one_right hA hu) le_rfl (geom k hk).1) (fun k hk => scalar k (by omega)) (scalar (i+1) le_rfl)
  have L₀ : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have kd₀ : 0 ≤ kd := by dsimp only [kd]; positivity
  have matgrade : SpatialGevreyL2 (read i D) (kd*gain i) (8*R) := by
    apply spatialGevreyL2_mono (by positivity) (by positivity) _ (by linarith only [hR] : 2*(4*R) ≤ 8*R) mat
    calc
      _ = kd*μ^2 := by dsimp only [kd,L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weak i) kd₀
  let G := ((D+grad u)-cd u)-ds+(grad κ-cd κ)
  have eq : EqOn F G Ω := formula
  have slice : EqOn (fun z => orderedDerivativeWithin Ω α F (z,θ))
      (fun z => orderedDerivativeWithin Ω α G (z,θ)) S := fun z hz =>
    orderedDerivativeWithin_congr_eqOn eq α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  have rg : read i F = read i G := funext fun x => orderedDerivativeWithin_congr_eqOn slice (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  have pair {f h : SpaceTime × ℝ → ℝ} {p q : ℝ} (sf : ContDiffOn ℝ ∞ f Ω) (sh : ContDiffOn ℝ ∞ h Ω)
      (g₁ : SpatialGevreyL2 (read i f) (p*gain i) (8*R)) (g₂ : SpatialGevreyL2 (read i h) (q*gain i) (8*R)) :
      SpatialGevreyL2 (read i (f+h)) ((p+q)*gain i) (8*R) ∧ SpatialGevreyL2 (read i (f-h)) ((p+q)*gain i) (8*R) := by
    rw [add_mul]
    exact closed_profile_mixed_add_sub hT t (d i) α θ f h sf sh g₁ g₂
  have plus := (pair sD (sgrad su) matgrade gu).1
  have left := (pair (sD.add (sgrad su)) (scd su) plus du).2
  have slow := (pair ((sD.add (sgrad su)).sub (scd su)) sds left dsgrade).2
  have fast := (pair (sgrad sk) (scd sk) gκ dκ).2
  rw [rg,show longitudinalScalarCost i R A*B = kd+kg+kv+ks+(kg+kv) by dsimp only [longitudinalScalarCost,kd,kg,kv,ks,L,J]; ring]
  exact (pair (((sD.add (sgrad su)).sub (scd su)).sub sds) ((sgrad sk).sub (scd sk)) slow fast).1

end ChaplyginBlowup.Seed
