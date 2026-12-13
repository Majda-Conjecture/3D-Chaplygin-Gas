import ChaplyginBlowup.SeedPhysicalProfileGrades
import ChaplyginBlowup.SeedPhysicalProfileSliceRates
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! The whole state in a lower order product admits a linear Mach
bound. This uses only the linear, undifferentiated L² bound for its
mean sound. The separate sharper scalar grades are retained elsewhere. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def profileTimeAngleSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (U : SpaceTime × ℝ → E) (t : ℝ) (i j : ℕ) (θ : ℝ) (x : Space) : E :=
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
    (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U (z,θ)) (t,x)

theorem profileTimeAngleSlice_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (U : SpaceTime × ℝ → E) (P : E →L[ℝ] F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → ContDiff ℝ ∞ (profileTimeAngleSlice T U t i j θ) ∧
      profileTimeAngleSlice T (P ∘ U) t i j θ = P ∘ profileTimeAngleSlice T U t i j θ := by
  intro S Ω su
  let d := List.replicate i ((1,0):SpaceTime)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let f (z : SpaceTime) := orderedDerivativeWithin Ω α U (z,θ)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
  have sf : ContDiffOn ℝ ∞ f S := (orderedDerivativeWithin_contDiffOn ho su α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ _⟩)
  have ang : EqOn (fun z => orderedDerivativeWithin Ω α (P ∘ U) (z,θ)) (P ∘ f) S := fun z hz =>
    orderedDerivativeWithin_map ho su P α (show (z,θ) ∈ Ω from ⟨hz,mem_univ _⟩)
  refine ⟨contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sf d).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩)),?_⟩
  funext x
  have hx : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  exact (orderedDerivativeWithin_congr_eqOn ang d hx).trans (orderedDerivativeWithin_map hs sf P d hx)

theorem CompletedProfileMixedGrades.fixed_angle_state {T X μ : ℝ} (hT : 0 < T) (hx : 0 ≤ X)
    (hμ : 0 ≤ μ) (hu : μ ≤ 1) {b q : ℕ} {U : SoundProfile} (g : CompletedProfileMixedGrades T X μ b q U)
    (t : Icc (0:ℝ) T) (i : ℕ) (hi : i ≤ b) (j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z := X^q
    let C := ‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖
    let H := C*(μ*Z*(4*Z)^j*(j.factorial:ℝ)^2)
    ContDiffOn ℝ ∞ U Ω → SpatialGevreyL2 (profileTimeAngleSlice T U t i j θ) H (4*Z) ∧
      SpatialGevreySup (profileTimeAngleSlice T U t i j θ) H (4*Z) := by
  intro S Ω Z C H su
  let πv := fst ℝ Space ℝ
  let πc := snd ℝ Space ℝ
  let v := profileTimeAngleSlice T (πv ∘ U) t i j θ
  let c := profileTimeAngleSlice T (πc ∘ U) t i j θ
  let Q := profileTimeAngleSlice T U t i j θ
  have weak (n : ℕ) : μ^(if n=0 then 1 else 2 : ℕ) ≤ μ := by
    split
    · simp
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ
  have cap (l : List (Fin 3)) : 0 ≤ X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2 :=
    mul_nonneg (pow_nonneg hx _) (sq_nonneg _)
  have gv := fixed_angle_profile_rates hT hx hμ t i j q su.fst
    (fun l => (g t i hi j l).1.mono (mul_le_mul_of_nonneg_right (weak i) (cap l))) θ
  have gc := fixed_angle_profile_rates hT hx hμ t i j q su.snd
    (fun l => (g t i hi j l).2.2.mono (mul_le_mul_of_nonneg_right (weak (i+j+l.length)) (cap l))) θ
  obtain ⟨smooth,hv⟩ := profileTimeAngleSlice_map hT t i j θ U πv su
  have hc := (profileTimeAngleSlice_map hT t i j θ U πc su).2
  have sv : ContDiff ℝ ∞ v := by
    change ContDiff ℝ ∞ (profileTimeAngleSlice T (πv ∘ U) t i j θ)
    rw [hv]
    exact πv.contDiff.comp smooth
  have sc : ContDiff ℝ ∞ c := by
    change ContDiff ℝ ∞ (profileTimeAngleSlice T (πc ∘ U) t i j θ)
    rw [hc]
    exact πc.contDiff.comp smooth
  let iv := inl ℝ Space ℝ
  let ic := inr ℝ Space ℝ
  have join : Q = (fun x => iv (v x)+ic (c x)) := by
    funext x
    have vv : v x = (Q x).fst := congrFun hv x
    have cc : c x = (Q x).snd := congrFun hc x
    rw [vv,cc]
    apply Prod.ext <;> simp [iv,ic]
  change SpatialGevreyL2 Q H (4*Z) ∧ SpatialGevreySup Q H (4*Z)
  rw [join]
  dsimp only [H,C]
  rw [add_mul]
  exact ⟨(gv.1.postcomp sv iv).add (iv.contDiff.comp sv) (ic.contDiff.comp sc) (gc.1.postcomp sc ic),
    (gv.2.postcomp sv iv).add (iv.contDiff.comp sv) (ic.contDiff.comp sc) (gc.2.postcomp sc ic)⟩

end ChaplyginBlowup.Seed
