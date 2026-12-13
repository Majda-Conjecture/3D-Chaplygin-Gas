import ChaplyginBlowup.SeedSlowProductComponentGrades

/-! Sum the actual slow and fast terms of the known source at layer n.
Velocity and sound have distinct Mach orders throughout the finite sums. -/
noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem exists_profileKnownForce_spatial_Mach_grades (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : ℕ → SoundProfile) (m : Space → Space) (t θ : ℝ)
      {H R μ : ℝ}, 1 ≤ H → 0 ≤ R → 0 ≤ μ → μ ≤ 1 →
      let z (x : Space) := ((t,x),θ)
      let U (k : ℕ) (x : Space) := V k (z x)
      let D (k : ℕ) (i : Fin 3) (x : Space) := profileSlowJet (V k) (z x) (0,axis i)
      let A (k : ℕ) (x : Space) := profileAngleDerivative (V k) (z x)
      ContDiff ℝ ∞ m → SpatialGevreySup m H R →
      (∀ k, 1 ≤ k → k < n → ContDiff ℝ ∞ (U k) ∧
        SpatialGevreySup (fun x => (U k x).fst) (H*μ) R ∧
        SpatialGevreySup (fun x => (U k x).snd) (H*μ^2) R ∧
        (∀ i, ContDiff ℝ ∞ (D k i) ∧ SpatialGevreyL2 (fun x => (D k i x).fst) (H*μ) R ∧
          SpatialGevreyL2 (fun x => (D k i x).snd) (H*μ^2) R) ∧
        (2 ≤ k → ContDiff ℝ ∞ (A k) ∧ SpatialGevreyL2 (fun x => (A k x).fst) (H*μ) R ∧
          SpatialGevreyL2 (fun x => (A k x).snd) (H*μ^2) R)) →
      let G (x : Space) := profileKnownForce n (m x) V (z x)
      SpatialGevreyL2 (fun x => (G x).fst) (C*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (G x).snd) (C*H^3*μ^3) (2*(2*R)) := by
  obtain ⟨Ks,hs,slow⟩ := exists_profileSlowProduct_Mach_grades
  obtain ⟨Kf,hf,fast⟩ := exists_profileFastProduct_Mach_grades
  let S := profileLevelPairs 1 (n-1) n
  let F := profileLevelPairs 2 (n-1) (n+1)
  let C := 1+(S.card:ℝ)*Ks+(F.card:ℝ)*Kf
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro V m t θ H R μ hH hR hμ hμ₁ z U D A hm gm lower G
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  let P (p : ℕ × ℕ) (x : Space) := soundSpaceOperator (U p.1 x) (profileSlowJet (V p.2) (z x))
  let Q (p : ℕ × ℕ) (x : Space) := profileFastProduct (m x) (U p.1 x) (A p.2 x)
  have ix {k : ℕ} {p : ℕ × ℕ} {q : ℕ} (hk : 1 ≤ k) (hp : p ∈ profileLevelPairs k (n-1) q) :
      k ≤ p.1 ∧ p.1 < n ∧ k ≤ p.2 ∧ p.2 < n := by
    simp only [profileLevelPairs,mem_filter,mem_product,Finset.mem_Icc] at hp
    omega
  have hP (p) (hp : p ∈ S) :
      ContDiff ℝ ∞ (P p) ∧ SpatialGevreyL2 (fun x => (P p x).fst) (Ks*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (P p x).snd) (Ks*H^3*μ^3) (2*(2*R)) := by
    obtain ⟨ha,hb,hc,hd⟩ := ix (k := 1) le_rfl hp
    obtain ⟨hu,gu,gs,_⟩ := lower p.1 ha hb
    obtain ⟨_,_,_,gD,_⟩ := lower p.2 hc hd
    have sm (i : Fin 3) : ContDiff ℝ ∞ (fun x => profileFastProduct (axis i) (U p.1 x) (D p.2 i x)) := by
      have d := (gD i).1
      change ContDiff ℝ ∞ (fun x : Space => ⟪axis i,(U p.1 x).fst⟫_ℝ • D p.2 i x -
        (U p.1 x).snd • ((D p.2 i x).snd • axis i,⟪axis i,(D p.2 i x).fst⟫_ℝ))
      exact (((contDiff_const (c := axis i)).inner ℝ hu.fst).smul d).sub
        (hu.snd.smul ((d.snd.smul contDiff_const).prodMk ((contDiff_const (c := axis i)).inner ℝ d.fst)))
    refine ⟨?_,slow hH hR hμ hμ₁ hu.fst hu.snd (fun i => (gD i).1) gu gs (fun i => (gD i).2)⟩
    have he : P p = fun x => ∑ i : Fin 3, profileFastProduct (axis i) (U p.1 x) (D p.2 i x) :=
      funext fun x => slow_product_as_coordinate_products _ _
    rw [he]; exact ContDiff.sum (fun i _ => sm i)
  have hQ (p) (hp : p ∈ F) :
      ContDiff ℝ ∞ (Q p) ∧ SpatialGevreyL2 (fun x => (Q p x).fst) (Kf*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (Q p x).snd) (Kf*H^3*μ^3) (2*(2*R)) := by
    obtain ⟨ha,hb,hc,hd⟩ := ix (k := 2) (by decide) hp
    obtain ⟨hu,gu,gs,_⟩ := lower p.1 (by omega) hb
    obtain ⟨d,gv,gc⟩ := (lower p.2 (by omega) hd).2.2.2.2 hc
    refine ⟨?_,fast (zero_le_one.trans hH) hR hμ hμ₁ hm hu.fst d.fst hu.snd d.snd gm gu gs gv gc⟩
    change ContDiff ℝ ∞ (fun x : Space => ⟪m x,(U p.1 x).fst⟫_ℝ • A p.2 x -
      (U p.1 x).snd • ((A p.2 x).snd • m x,⟪m x,(A p.2 x).fst⟫_ℝ))
    exact ((hm.inner ℝ hu.fst).smul d).sub (hu.snd.smul ((d.snd.smul hm).prodMk (hm.inner ℝ d.fst)))
  have budget {d : ℕ} : (∑ _p ∈ S, Ks*H^3*μ^d)+(∑ _p ∈ F, Kf*H^3*μ^d) ≤ C*H^3*μ^d := by
    simp only [sum_const,nsmul_eq_mul]
    have hg : 0 ≤ H^3*μ^d := mul_nonneg (pow_nonneg (zero_le_one.trans hH) _) (pow_nonneg hμ _)
    dsimp only [C]; nlinarith only [hg]
  have hrad : 0 ≤ 2*(2*R) := by positivity
  change SpatialGevreyL2 (fun x => ((∑ p ∈ S, P p x)+(∑ p ∈ F,Q p x)).fst) _ _ ∧
    SpatialGevreyL2 (fun x => ((∑ p ∈ S, P p x)+(∑ p ∈ F,Q p x)).snd) _ _
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum]
  constructor
  · have a := SpatialGevreyL2.finset_sum S (fun p hp => (hP p hp).1.fst) (fun p hp => (hP p hp).2.1)
    have b := SpatialGevreyL2.finset_sum F (fun p hp => (hQ p hp).1.fst) (fun p hp => (hQ p hp).2.1)
    exact spatialGevreyL2_mono (by positivity) hrad budget le_rfl
      (a.add (ContDiff.sum fun p hp => (hP p hp).1.fst) (ContDiff.sum fun p hp => (hQ p hp).1.fst) b)
  · have a := SpatialGevreyL2.finset_sum S (fun p hp => (hP p hp).1.snd) (fun p hp => (hP p hp).2.2)
    have b := SpatialGevreyL2.finset_sum F (fun p hp => (hQ p hp).1.snd) (fun p hp => (hQ p hp).2.2)
    exact spatialGevreyL2_mono (by positivity) hrad budget le_rfl
      (a.add (ContDiff.sum fun p hp => (hP p hp).1.snd) (ContDiff.sum fun p hp => (hQ p hp).1.snd) b)

end ChaplyginBlowup.Seed
