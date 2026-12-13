import ChaplyginBlowup.SeedSeparatedProfileMixedNorms
import ChaplyginBlowup.SeedActualFirstAcousticAllTime
import ChaplyginBlowup.SeedAngularPrimitiveGevrey

/-! The actual V₁ and both components of the incoming P₂, with one choice
of the entire finite history and with all constants fixed before the Mach
number. The outermost derivatives are the spatial and angular derivatives
of the physical time jet as in the manuscript. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_first_two_inputs_mixed_norms (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt : ℝ, ∃ k : ℕ,
    0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
    1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 ≤ N →
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
      (∀ e, (V 1 e).snd = 0) ∧
      let T := τ/μ
      ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
        let size := X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
        let v := μ^(if i = 0 then 1 else 2 : ℕ)*size
        ProfileMixedBounds (profileMixedJet T (fun e => (V 1 e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).snd) t i j l) (μ^2*size) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,hτ₀,hμ₀,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,choose⟩ :=
    exists_actualSeed_first_acoustic_time_coefficients b
  obtain ⟨E,hE,angle⟩ := exists_profile_constant
  obtain ⟨D,hD,primitive⟩ := exists_normalizedPrimitive_profile_Gevrey
  let Aθ := max E D
  let c := 1+C
  let p := (b+1)*4
  have oneC : 1 ≤ c := le_add_of_nonneg_right hC.le
  have oneA : 1 ≤ Aθ := hE.trans (le_max_left _ _)
  obtain ⟨kv,vec⟩ := separated_profile_mixed_norms (F := Space) oneC oneA p
  obtain ⟨ks,scalar⟩ := separated_profile_mixed_norms (F := ℝ) oneC oneA p
  refine ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,max kv ks,hτ₀,hμ₀,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  obtain ⟨w,φ,m,a,P₂,V,K,hist,coeffs⟩ := choose X hX hτ leτ hμ leμ N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,sa,_,_,_,_,_,sP,_,_,one,_⟩ := hist
  refine ⟨fun e => by rw [one],?_⟩
  intro T t i hi j l size v
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let Y := (X^1000)^(b+1)
  let H := c*(X^1000)^p
  let g := profile (angularWidth X)
  let f := normalizedPrimitive period g
  have x₁ := one_le_two.trans hX
  have y₁ : 1 ≤ Y := one_le_pow₀ (one_le_pow₀ x₁)
  have y₀ := zero_le_one.trans y₁
  have p4 : (X^1000)^p = Y^4 := pow_mul _ _ _
  have height : C*Y^4 ≤ H := by
    dsimp only [H]
    rw [p4]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg y₀ _)
  have radius : C*Y ≤ H := (mul_le_mul_of_nonneg_left
    (show Y ≤ Y^4 by simpa only [pow_one] using pow_le_pow_right₀ y₁ (by decide : 1 ≤ 4)) hC.le).trans height
  have hν : 0 < angularWidth X := inv_pos.mpr (pow_pos (zero_lt_two.trans_le hX) _)
  have hν₁ : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ x₁)
  obtain ⟨sf,_,gf⟩ := primitive _ hν hν₁
  have sg : ContDiff ℝ ∞ g := profile_smooth hν hν₁
  have angleMono {B' : ℝ} (hB' : 1 ≤ B') (le : B' ≤ Aθ) (n : ℕ) :
      B'^(n+1)*(n.factorial:ℝ)^2*((angularWidth X)⁻¹)^n ≤ Aθ^(n+1)*(n.factorial:ℝ)^2*((angularWidth X)⁻¹)^n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hB') le _) (sq_nonneg _))
      (pow_nonneg (inv_nonneg.mpr hν.le) _)
  have gg n θ := (angle _ hν hν₁ n θ).trans (angleMono hE (le_max_left _ _) n)
  have ff n θ := (gf n θ).trans (angleMono hD (le_max_right _ _) n)
  obtain ⟨rep,sv,ss,rates⟩ := coeffs
  obtain ⟨gv,gc,ga⟩ := rates t i hi
  have widen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space → F} {ε : ℝ} (hε : 0 ≤ ε)
      (h : SpatialGevreyL2 u (C*Y^4*ε) (C*Y)) : SpatialGevreyL2 u (H*ε) H :=
    spatialGevreyL2_mono (by positivity) (mul_nonneg hC.le y₀) (mul_le_mul_of_nonneg_right height hε) radius h
  have move {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hk : k ≤ max kv ks) :
      ε*X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2 ≤ ε*size := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ x₁ (Nat.mul_le_mul_right _ hk)) (sq_nonneg _)) hε
  have sV : ContDiffOn ℝ ∞ (fun z => (V 1 z).fst) Ω := by
    rw [one]
    exact (sg.comp contDiff_snd).contDiffOn.smul (sa.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
  have repV (z : SpaceTime) (_hz : z ∈ S) (θ : ℝ) : (V 1 (z,θ)).fst = g θ • a z := by rw [one]
  have ε₀ := pow_nonneg hμ.le (if i = 0 then 1 else 2 : ℕ)
  have aJ := vec X hX (div_pos hτ hμ) sg gg sV sa repV t i ε₀ (widen ε₀ ga) j l
  have vJ := vec X hX (div_pos hτ hμ) sf ff sP.fst sv
    (fun z hz θ => congrArg Prod.fst (rep z hz θ)) t i ε₀ (widen ε₀ gv) j l
  have cJ := scalar X hX (div_pos hτ hμ) sf ff sP.snd ss
    (fun z hz θ => congrArg Prod.snd (rep z hz θ)) t i (sq_nonneg μ) (widen (sq_nonneg μ) gc) j l
  exact ⟨aJ.mono (move ε₀ (le_max_left _ _)),vJ.mono (move ε₀ (le_max_left _ _)),
    cJ.mono (move (sq_nonneg μ) (le_max_right _ _))⟩

end ChaplyginBlowup.Seed
