import ChaplyginBlowup.SeedMeanSourcePositiveTime
import ChaplyginBlowup.SeedFiniteMeanSourceGrades

/-! The undifferentiated force and all requested positive time orders
are those of one selected source. At interior times the closed profile
jets coincide with the open derivatives in the original recursion. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem closedMeanSource_spatial_and_time (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H T p R μ : ℝ}, 1 ≤ H → 0 < T → 0 < p → 0 ≤ R → 0 ≤ μ → μ ≤ 1 →
      ∀ (n : ℕ) (m : SpaceTime → Space) (V : ℕ → SoundProfile) (F : SpaceTime → SoundState) (K : Set Space),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      IsCompact K → ContDiffOn ℝ ∞ F S → (∀ t ∈ Icc 0 T, ∀ x ∉ K, F (t,x) = 0) →
      ContDiffOn ℝ ∞ m S → (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
      EqOn F (fun z => -averageOf p (fun β => profileKnownForce k (m z) V (z,β)+
        (⟪m z,(V k (z,β)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,β)).fst,0))) O →
      (∀ t : Icc (0:ℝ) T, ∀ θ ∈ Icc 0 p, MeanSourceTimeInputs T μ H R k n t m V θ) →
      ∀ t : Icc (0:ℝ) T,
        SpatialGevreyL2 (fun x => (F (t,x)).fst) (C*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (F (t,x)).snd) (C*H^3*μ^3) (2*(2*R)) ∧
        ∀ q, 0 < q → q ≤ n →
          let d := List.replicate q ((1,0):SpaceTime)
          SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => (F z).fst) (t,x))
            (meanProfileTimeBudget k q H*μ^3) (2*(2*R)) ∧
          SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => (F z).snd) (t,x))
            (meanProfileTimeBudget k q H*μ^3) (2*(2*R)) := by
  obtain ⟨C,hC,zero⟩ := exists_closedMeanSource_spatial_grades k hk
  refine ⟨C,hC,?_⟩
  intro H T p R μ hH hT hp hR hμ hμ₁ n m V F K S O hK hF off hm reg eq lo
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have oz : O ×ˢ (univ : Set ℝ) ⊆ S ×ˢ (univ : Set ℝ) := prod_mono os Subset.rfl
  have bounds := zero hp hT hμ hμ₁ hH hR m V F K hK hF off eq (hm.mono os) (fun j hj => (reg j hj).mono oz) (by
    intro s hs
    let t : Icc (0:ℝ) T := ⟨s,Ioo_subset_Icc_self hs⟩
    have gm := (lo t 0 ⟨le_rfl,hp.le⟩ 0 (Nat.zero_le n)).1
    refine ⟨by simpa only [t,List.replicate_zero,orderedDerivativeWithin,ite_true,if_pos rfl,pow_zero,mul_one] using gm,?_⟩
    intro θ hθ
    have h := (lo t θ hθ 0 (Nat.zero_le n)).2
    have hd (j : ℕ) (x : Space) : fderivWithin ℝ (V j) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) ((s,x),θ) =
        fderiv ℝ (V j) ((s,x),θ) := fderivWithin_of_mem_nhds
      (mem_of_superset (((isOpen_Ioo.prod isOpen_univ).prod isOpen_univ).mem_nhds (show ((s,x),θ) ∈ O ×ˢ univ from ⟨⟨hs,mem_univ x⟩,mem_univ θ⟩)) oz)
    simpa only [t,List.replicate_zero,orderedDerivativeWithin,ite_true,if_pos rfl,Nat.add_zero,pow_one,
      profileSlowJet,profileAngleDerivative,comp_apply,inl_apply,hd] using h)
  intro t
  refine ⟨(bounds t t.property).1,(bounds t t.property).2,?_⟩
  intro q hq hqn
  exact meanSource_positive_time k q hk hq hH hT hp hR hμ hμ₁ t m V F hF hm reg eq
    (fun θ hθ b hb => lo t θ hθ b (hb.trans hqn))

end ChaplyginBlowup.Seed
