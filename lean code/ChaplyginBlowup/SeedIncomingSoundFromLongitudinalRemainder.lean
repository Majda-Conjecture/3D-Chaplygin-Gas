import ChaplyginBlowup.SeedAngularPrimitiveMixedTime
import ChaplyginBlowup.SeedPreparedTransverseProjectionMixed
import ChaplyginBlowup.SeedLongitudinalReadoutTime

/-! The sound component of the next incoming profile depends only on
the velocity of the longitudinal remainder. The coefficient has no
angular dependence. Its fixed-time bound and the angular Gevrey factor
therefore occur separately in every mixed derivative. -/
noncomputable section
open Set ContinuousLinearMap MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem longitudinal_inverse_primitive_components (p c : ℝ) (m : Space)
    (F : ℝ → SoundState) (hF : Continuous F) (θ : ℝ) :
    let b := (c*‖m‖^2)⁻¹ • m;
    -phaseAcousticInverse c m (normalizedPrimitive p F θ) =
      (normalizedPrimitive p (fun s => (F s).snd) θ • b,
       ⟪b,normalizedPrimitive p (fun s => (F s).fst) θ⟫_ℝ) := by
  intro b
  let Z := normalizedPrimitive p F θ
  have pr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (π : SoundState →L[ℝ] E) : π Z = normalizedPrimitive p (fun s => π (F s)) θ := by
    have hi : Continuous (fun y : ℝ => ∫ s in (0:ℝ)..y, F s) :=
      continuous_iff_continuousAt.mpr fun y => (hF.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
    dsimp only [Z,normalizedPrimitive,averageOf]
    simp only [map_sub,map_smul,π.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)]
    rw [π.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
  have vc : Z.fst = normalizedPrimitive p (fun s => (F s).fst) θ := pr (fst ℝ Space ℝ)
  have sc : Z.snd = normalizedPrimitive p (fun s => (F s).snd) θ := pr (snd ℝ Space ℝ)
  rw [← vc,← sc]
  apply Prod.ext
  · change -((-Z.snd / _) • _) = _
    simp [b,div_eq_mul_inv,smul_smul]
  · change -(-⟪_,Z.fst⟫_ℝ / _) = _
    simp [b,div_eq_mul_inv,real_inner_smul_left,mul_comm]

theorem longitudinal_inverse_primitive_on_slab {p T : ℝ} (hp : 0 ≤ p) (hT : 0 < T)
    (c : SpaceTime → ℝ) (m : SpaceTime → Space) (U F : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ F Ω →
    (∀ e ∈ Ω, U e = -phaseAcousticInverse (c e.1) (m e.1) (normalizedPrimitive p (fun β => F (e.1,β)) e.2)) →
    ContDiffOn ℝ ∞ U Ω ∧ ∀ e ∈ Ω, U e =
      (normalizedPrimitive p (fun β => (F (e.1,β)).snd) e.2 • b e.1,
       ⟪b e.1,normalizedPrimitive p (fun β => (F (e.1,β)).fst) e.2⟫_ℝ) := by
  intro S Ω b sb sf hear
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have formula e (he : e ∈ Ω) := (hear e he).trans
    (longitudinal_inverse_primitive_components p (c e.1) (m e.1) (fun s => F (e.1,s))
      (continuousOn_univ.mp (sf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s _ => ⟨he.1,mem_univ s⟩))) e.2)
  have lift : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => b e.1) Ω :=
    sb.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  have pc := normalizedPrimitive_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
    ((convex_Icc _ _).prod convex_univ) hs hp sf.snd
  have pv := normalizedPrimitive_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
    ((convex_Icc _ _).prod convex_univ) hs hp sf.fst
  exact ⟨((pc.smul lift).prodMk (lift.inner ℝ pv)).congr (fun e he => formula e he),formula⟩

theorem incoming_sound_from_longitudinal_velocity_mixed {p T A B R μ : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) {K : Set Space} (hK : IsCompact K)
    (i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ) (m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (U F : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    let d (l : ℕ) := List.replicate l ((1,0):SpaceTime)
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ F Ω →
    (∀ y ∈ S, y.2 ∉ K → ∀ β, F (y,β) = 0) →
    (∀ y ∈ S, Function.Periodic (fun β => F (y,β)) p ∧ averageOf p (fun β => F (y,β)) = 0) →
    (∀ e ∈ Ω, U e = -phaseAcousticInverse (c e.1) (m e.1) (normalizedPrimitive p (fun β => F (e.1,β)) e.2)) →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) b (t,x)) A R) →
    (∀ k ≤ i, ∀ β, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α (j-1)) (fun e => (F e).fst) (z,β)) (t,x)) (B*μ^2) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω (α j) (fun e => (U e).snd) (z,θ)) (t,x))
      (((2:ℝ)^i*(‖innerSL ℝ (E := Space)‖*A*((max 1 (2*p))*B)))*μ^2) (2*R) := by
  intro S Ω b d α sb sF off pm form bg fg
  let fv (e : SpaceTime × ℝ) := (F e).fst
  let prim (e : SpaceTime × ℝ) := normalizedPrimitive p (fun s => fv (e.1,s)) e.2
  let q (z : SpaceTime) := orderedDerivativeWithin Ω (α j) prim (z,θ)
  let dot := innerSL ℝ (E := Space)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have sp : ContDiffOn ℝ ∞ prim Ω := normalizedPrimitive_contDiffOn_product
    (isClosed_Icc.prod isClosed_univ) ((convex_Icc _ _).prod convex_univ) hs hp.le sF.fst
  have sq : ContDiffOn ℝ ∞ q S := (orderedDerivativeWithin_contDiffOn ho sp (α j)).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have cont (z : SpaceTime) (hz : z ∈ S) : Continuous (fun β => F (z,β)) := continuousOn_univ.mp
    (sF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun β _ => ⟨hz,mem_univ β⟩))
  have pmv (z : SpaceTime) (hz : z ∈ S) :
      Function.Periodic (fun β => fv (z,β)) p ∧ averageOf p (fun β => fv (z,β)) = 0 := by
    let π := fst ℝ Space ℝ
    refine ⟨fun s => congrArg Prod.fst ((pm z hz).1 s),?_⟩
    calc
      _ = p⁻¹ • π (∫ s in (0:ℝ)..p, F (z,s)) := congrArg (p⁻¹ • ·)
        (π.intervalIntegral_comp_comm ((cont z hz).intervalIntegrable _ _))
      _ = π (averageOf p (fun s => F (z,s))) := (map_smul π _ _).symm
      _ = 0 := (congrArg π (pm z hz).2).trans π.map_zero
  have eq : EqOn (fun e => (U e).snd) (fun e => dot (b e.1) (prim e)) Ω := by
    intro e he
    exact congrArg Prod.snd ((form e he).trans
      (longitudinal_inverse_primitive_components p (c e.1) (m e.1) _ (cont e.1 he.1) e.2))
  have move : EqOn (fun z => orderedDerivativeWithin Ω (α j) (fun e => (U e).snd) (z,θ))
      (fun z => dot (b z) (q z)) S := fun z hz =>
    (orderedDerivativeWithin_congr_eqOn eq (α j) (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)).trans
      (closedProfile_angleJet_multiplier hs (dot.contDiff.comp_contDiffOn sb) sp j hz θ)
  have bound := bilinear_time_uniform_grade dot hT hR hA
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (mul_nonneg hB (sq_nonneg μ))) i t b q sb sq bg
    (fun k hk => closed_angular_primitive_mixed_grade hp hT (mul_nonneg hB (sq_nonneg μ)) hR hK
      fv t (d k) j θ sF.fst
      (fun z hz hx β => congrArg Prod.fst (off z hz hx β)) pmv (fg k hk))
  have word := funext fun x : Space => orderedDerivativeWithin_congr_eqOn move (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [word,show ((2:ℝ)^i*(‖innerSL ℝ (E := Space)‖*A*((max 1 (2*p))*B)))*μ^2 =
    (2:ℝ)^i*(‖dot‖*A*((max 1 (2*p))*(B*μ^2))) by dsimp only [dot]; ring]
  exact bound

end ChaplyginBlowup.Seed
