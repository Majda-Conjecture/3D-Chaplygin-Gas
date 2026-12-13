import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.NewtonCarlemanControl
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
Use the scaled coordinate-derivative form of the integer spatial
Sobolev estimates, with the time derivative taken on the closed slab.
The weighted field and its derivatives are the actual physical functions.
-/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orderedDerivativeWithin_add_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : UniqueDiffOn ℝ S) {u v : X → E}
    (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S) (l : List X) :
    EqOn (orderedDerivativeWithin S l (u+v))
      (orderedDerivativeWithin S l u+orderedDerivativeWithin S l v) S := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons e l ih =>
    intro x hx
    have hU := (orderedDerivativeWithin_contDiffOn hS hu l).differentiableOn (by simp) x hx
    have hV := (orderedDerivativeWithin_contDiffOn hS hv l).differentiableOn (by simp) x hx
    change fderivWithin ℝ (orderedDerivativeWithin S l (u+v)) S x e =
      (fderivWithin ℝ (orderedDerivativeWithin S l u) S x) e+
        (fderivWithin ℝ (orderedDerivativeWithin S l v) S x) e
    rw [fderivWithin_congr' ih hx,fderivWithin_add (hS x hx) hU hV,add_apply]

private theorem orderedDerivativeWithin_zero_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (l : List X) : orderedDerivativeWithin S l (0 : X → E) = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    funext z
    change fderivWithin ℝ (orderedDerivativeWithin S l (0 : X → E)) S z e = 0
    rw [ih,fderivWithin_zero] <;> rfl

theorem orderedDerivativeWithin_finsetSum {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : UniqueDiffOn ℝ S) (u : ι → X → E) (s : Finset ι)
    (hu : ∀ i ∈ s, ContDiffOn ℝ ∞ (u i) S) (l : List X) :
    EqOn (orderedDerivativeWithin S l (∑ i ∈ s,u i))
      (fun x => ∑ i ∈ s, orderedDerivativeWithin S l (u i) x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => intro z _; simp [orderedDerivativeWithin_zero_eq]
  | insert i s hi ih =>
    have hi' := hu i (Finset.mem_insert_self ..)
    have hu' (j : ι) (hj : j ∈ s) := hu j (Finset.mem_insert_of_mem hj)
    have hs : ContDiffOn ℝ ∞ (∑ j ∈ s,u j) S := by
      rw [show (∑ j ∈ s,u j) = (fun x => ∑ j ∈ s,u j x) from funext fun x => by simp only [Finset.sum_apply]]
      exact ContDiffOn.sum (s := s) hu'
    intro z hz
    simp only [Finset.sum_insert hi]
    rw [orderedDerivativeWithin_add_eq hS hi' hs l hz]
    change orderedDerivativeWithin S l (u i) z+orderedDerivativeWithin S l (∑ j ∈ s,u j) z = _
    rw [ih hu' hz]

def weightedSlabJet (T : ℝ) (W : Space → ℝ) (U : SpaceTime → E)
    (h : ℕ) (l : List (Fin 3)) : SpaceTime → E :=
  orderedDerivativeWithin (Icc 0 T ×ˢ (univ : Set Space))
    (l.map (fun i => ((0,axis i):SpaceTime)) ++ List.replicate h ((1,0):SpaceTime))
    (fun z => W z.2 • U z)

theorem weightedSlabJet_add_eq {T : ℝ} (hT : 0 < T)
    {W : Space → ℝ} (hW : ContDiff ℝ ∞ W) {U V : SpaceTime → E}
    (hU : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space)))
    (hV : ContDiffOn ℝ ∞ V (Icc 0 T ×ˢ (univ : Set Space))) (h : ℕ) (l : List (Fin 3)) :
    EqOn (weightedSlabJet T W (U+V) h l) (weightedSlabJet T W U h l+weightedSlabJet T W V h l)
      (Icc 0 T ×ˢ (univ : Set Space)) := by
  let S := Icc 0 T ×ˢ (univ : Set Space)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hω : ContDiffOn ℝ ∞ (fun z : SpaceTime => W z.2) S :=
    (hW.comp contDiff_snd).contDiffOn
  unfold weightedSlabJet
  rw [show (fun z : SpaceTime => W z.2 • (U+V) z) = (fun z => W z.2 • U z)+(fun z => W z.2 • V z)
    from funext fun z => smul_add (W z.2) (U z) (V z)]
  exact orderedDerivativeWithin_add_eq hS (hω.smul hU) (hω.smul hV) _

theorem weightedSlabJet_zero (T : ℝ) (W : Space → ℝ) (h : ℕ) (l : List (Fin 3)) :
    weightedSlabJet T W (0 : SpaceTime → E) h l = 0 := by
  unfold weightedSlabJet
  rw [show (fun z : SpaceTime => W z.2 • (0 : SpaceTime → E) z) = 0 from funext fun _ => smul_zero _,
    orderedDerivativeWithin_zero_eq]

def weightedSlabJetNorm (T freq : ℝ) (W : Space → ℝ) (q j : ℕ)
    (U : SpaceTime → E) : ℝ≥0∞ :=
  ⨆ (t : Icc (0:ℝ) T)
    (a : {a : ℕ × List (Fin 3) // a.1 ≤ q ∧ a.1+a.2.length ≤ j}),
      ENNReal.ofReal (freq⁻¹^(a.1.1+a.1.2.length)) *
        eLpNorm (fun x => weightedSlabJet T W U a.1.1 a.1.2 (t,x)) 2 volume

theorem scaled_weightedSlabJet_le_norm {T freq : ℝ} (W : Space → ℝ) {q j h : ℕ}
    (U : SpaceTime → E) (l : List (Fin 3)) (t : Icc 0 T) (hq : h ≤ q) (hj : h+l.length ≤ j) :
    ENNReal.ofReal (freq⁻¹^(h+l.length)) *
      eLpNorm (fun x => weightedSlabJet T W U h l (t,x)) 2 volume ≤
        weightedSlabJetNorm T freq W q j U := by
  unfold weightedSlabJetNorm
  apply le_iSup_of_le t
  exact le_iSup (fun a : {a : ℕ × List (Fin 3) // a.1 ≤ q ∧ a.1+a.2.length ≤ j} =>
    ENNReal.ofReal (freq⁻¹^(a.1.1+a.1.2.length)) *
      eLpNorm (fun x => weightedSlabJet T W U a.1.1 a.1.2 (t,x)) 2 volume) ⟨(h,l),hq,hj⟩

theorem weightedSlabJetNorm_mono_order {T freq : ℝ} (W : Space → ℝ)
    (q : ℕ) {j k : ℕ} (hjk : j ≤ k) (U : SpaceTime → E) :
    weightedSlabJetNorm T freq W q j U ≤ weightedSlabJetNorm T freq W q k U := by
  apply iSup_le
  intro t
  apply iSup_le
  intro a
  exact scaled_weightedSlabJet_le_norm W U a.1.2 t a.property.1 (a.property.2.trans hjk)

theorem weightedSlabJetNorm_zero (T freq : ℝ) (W : Space → ℝ) (q j : ℕ) :
    weightedSlabJetNorm T freq W q j (0 : SpaceTime → E) = 0 := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro t
  apply iSup_le
  intro a
  simp [weightedSlabJet_zero]

set_option maxHeartbeats 10300000 in
theorem weightedSlabJetNorm_add_le {T freq : ℝ} (hT : 0 < T)
    {W : Space → ℝ} (hW : ContDiff ℝ ∞ W) (q j : ℕ) {U V : SpaceTime → E}
    (hU : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space)))
    (hV : ContDiffOn ℝ ∞ V (Icc 0 T ×ˢ (univ : Set Space))) :
    weightedSlabJetNorm T freq W q j (U+V) ≤
      weightedSlabJetNorm T freq W q j U+weightedSlabJetNorm T freq W q j V := by
  let S := Icc 0 T ×ˢ (univ : Set Space)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hω : ContDiffOn ℝ ∞ (fun z : SpaceTime => W z.2) S :=
    (hW.comp contDiff_snd).contDiffOn
  have hωU := hω.smul hU
  have hωV := hω.smul hV
  apply iSup_le
  intro t
  apply iSup_le
  intro a
  let h := a.1.1
  let l := a.1.2
  let d := l.map (fun i => ((0,axis i):SpaceTime)) ++ List.replicate h ((1,0):SpaceTime)
  let u (x : Space) := weightedSlabJet T W U h l (t,x)
  let v (x : Space) := weightedSlabJet T W V h l (t,x)
  let k := ENNReal.ofReal (freq⁻¹^(h+l.length))
  have hs : MapsTo (fun x : Space => ((t:ℝ),x)) univ S := fun _ _ => ⟨t.property,mem_univ _⟩
  have hu : Continuous u := continuousOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hS hωU d).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hs)
  have hv : Continuous v := continuousOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hS hωV d).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hs)
  have hSum : (fun x => weightedSlabJet T W (U+V) h l (t,x)) = u+v := by
    funext x
    exact weightedSlabJet_add_eq hT hW hU hV h l ⟨t.property,mem_univ x⟩
  change k*eLpNorm (fun x => weightedSlabJet T W (U+V) h l (t,x)) 2 volume ≤ _
  rw [hSum]
  calc
    _ ≤ k*(eLpNorm u 2 volume+eLpNorm v 2 volume) :=
      mul_le_mul' le_rfl (eLpNorm_add_le hu.aestronglyMeasurable hv.aestronglyMeasurable (by norm_num))
    _ = _ + _ := mul_add _ _ _
    _ ≤ _ := add_le_add (scaled_weightedSlabJet_le_norm W U l t a.property.1 a.property.2)
      (scaled_weightedSlabJet_le_norm W V l t a.property.1 a.property.2)

def weightedSlabCarleman (T freq G a : ℝ) (W : Space → ℝ) (q b : ℕ)
    (U : SpaceTime → E) : ℝ≥0∞ :=
  Newton.carlemanNorm (a*G) freq (fun m => weightedSlabJetNorm T freq W q (b+m) U)

theorem weightedSlabCarleman_zero (T freq G a : ℝ) (W : Space → ℝ) (q b : ℕ) :
    weightedSlabCarleman T freq G a W q b (0 : SpaceTime → E) = 0 := by
  simp [weightedSlabCarleman,Newton.carlemanNorm,weightedSlabJetNorm_zero]

theorem weightedSlabCarleman_antitone {T freq G : ℝ} (hFreq : 0 ≤ freq) (hG : 0 ≤ G)
    (W : Space → ℝ) (q b : ℕ) (U : SpaceTime → E) :
    Antitone (fun a => weightedSlabCarleman T freq G a W q b U) :=
  fun _ _ hab => Newton.carlemanNorm_antitone_radius hFreq (mul_le_mul_of_nonneg_right hab hG) _

theorem weightedSlabCarleman_add_le {T freq G a : ℝ} (hT : 0 < T)
    {W : Space → ℝ} (hW : ContDiff ℝ ∞ W) (q b : ℕ) {U V : SpaceTime → E}
    (hU : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space)))
    (hV : ContDiffOn ℝ ∞ V (Icc 0 T ×ˢ (univ : Set Space))) :
    weightedSlabCarleman T freq G a W q b (U+V) ≤
      weightedSlabCarleman T freq G a W q b U+weightedSlabCarleman T freq G a W q b V :=
  Newton.carlemanNorm_add_le _ _ _ (fun m => weightedSlabJetNorm_add_le hT hW q (b+m) hU hV)

theorem weightedSlabJetNorm_base_le_carleman (T freq G a : ℝ) (W : Space → ℝ) (q b : ℕ)
    (U : SpaceTime → E) :
    weightedSlabJetNorm T freq W q b U ≤ weightedSlabCarleman T freq G a W q b U := by
  simpa only [weightedSlabCarleman,Nat.add_zero] using Newton.le_carlemanNorm_order_zero (a*G) freq
    (fun m => weightedSlabJetNorm T freq W q (b+m) U)

end ChaplyginBlowup.Acoustic
