import ChaplyginBlowup.SoundJetFormula
import ChaplyginBlowup.SoundPhysicalSpatialJets

/-! The finitely many physical products in the differentiated sound system
converge in the uniform norm along the same spatial jet trajectories. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology BoundedContinuousFunction ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

theorem soundJetCurve_tendstoUniformly {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (F : ℕ → C(I,Cᵇ)) (Z : C(I,Cᵇ)) (h : Tendsto F atTop (𝓝 Z)) :
    TendstoUniformly (fun n (x : I × Space) => F n x.1 x.2) (fun x => Z x.1 x.2) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn x
  rw [dist_comm]
  exact ((BoundedContinuousFunction.dist_coe_le_dist x.2).trans
    (ContinuousMap.dist_apply_le_dist x.1)).trans_lt hn

set_option maxHeartbeats 8500000 in
theorem exists_soundPhysicalRHS_uniformSpatialLipschitz {I : Type*} [TopologicalSpace I]
    [CompactSpace I] (Z : List (Fin 3) → C(I,Cᵇ))
    (hD : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i :: l) t x)) x) (l : List (Fin 3)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t x y,
      ‖soundPhysicalRHS l (fun j => Z j t y)-soundPhysicalRHS l (fun j => Z j t x)‖ ≤ L*‖y-x‖ := by
  have hZ (l' : List (Fin 3)) (t : I) (x : Space) : ‖Z l' t x‖ ≤ ‖Z l'‖ :=
    ((Z l' t).norm_coe_le_norm x).trans ((Z l').norm_coe_le_norm t)
  let D (l' : List (Fin 3)) := ∑ i : Fin 3, ‖Z (i :: l')‖
  have hD₀ (l' : List (Fin 3)) : 0 ≤ D l' := Finset.sum_nonneg fun i _ => norm_nonneg (Z (i::l'))
  have hZero : soundSpatialDifferential (fun _ => 0) = 0 := by
    ext x
    simp [soundSpatialDifferential_apply]
  have hLip (j : List (Fin 3)) (t : I) (x y : Space) :
      ‖Z j t y-Z j t x‖ ≤ D j*‖y-x‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hD j t z).differentiableAt) _ (convex_univ : Convex ℝ (Set.univ : Set Space))
      (Set.mem_univ x) (Set.mem_univ y)
    intro z _
    rw [(hD j t z).fderiv]
    have hc := soundSpatialDifferential_sub_le (fun i => Z (i :: j) t z) (fun _ => 0)
    rw [hZero,sub_zero] at hc
    exact hc.trans (Finset.sum_le_sum fun i _ => by simpa only [sub_zero] using hZ (i :: j) t z)
  have hTerm (i : Fin 3) (j k : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x y,
      ‖soundJetProduct i j k (fun r => Z r t y)-soundJetProduct i j k (fun r => Z r t x)‖ ≤
        C*‖y-x‖ := by
    let s := if j = [] then soundRest else 0
    let B := soundPrincipal (axis i)
    let K := ‖B‖*(‖s‖+‖Z j‖)
    let k' := k ++ [i]
    refine ⟨K*D k'+‖B‖*D j*‖Z k'‖,by positivity,fun t x y => ?_⟩
    let A (z : Space) := B (s+Z j t z)
    have hA (z : Space) : ‖A z‖ ≤ K := (B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (hZ j t z)))
        (norm_nonneg _))
    have hAD : ‖A y-A x‖ ≤ ‖B‖*D j*‖y-x‖ := by
      rw [show A y-A x = B (Z j t y-Z j t x) by simp [A,← map_sub]]
      exact ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hLip j t x y) (norm_nonneg _))).trans_eq
        (mul_assoc _ _ _).symm
    change ‖A y (Z k' t y)-A x (Z k' t x)‖ ≤ _
    refine (norm_sound_clm_eval_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ K*(D k'*‖y-x‖)+(‖B‖*D j*‖y-x‖)*‖Z k'‖ :=
        add_le_add (mul_le_mul (hA y) (hLip k' t x y) (norm_nonneg _) (by positivity))
          (mul_le_mul hAD (hZ k' t x) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hList (i : Fin 3) (J : List (List (Fin 3) × List (Fin 3))) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t x y,
        ‖(J.map fun p => soundJetProduct i p.1 p.2 (fun r => Z r t y)).sum-
          (J.map fun p => soundJetProduct i p.1 p.2 (fun r => Z r t x)).sum‖ ≤ C*‖y-x‖ := by
    induction J with
    | nil => exact ⟨0,le_rfl,by simp⟩
    | cons a J ih =>
      obtain ⟨C,hC,hC'⟩ := hTerm i a.1 a.2
      obtain ⟨D',hD',hD''⟩ := ih
      refine ⟨C+D',add_nonneg hC hD',fun t x y => ?_⟩
      simp only [List.map_cons,List.sum_cons]
      rw [add_sub_add_comm,add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC' t x y) (hD'' t x y))
  have hDir (i : Fin 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x y,
      ‖soundPhysicalDirection i l (fun r => Z r t y)-
        soundPhysicalDirection i l (fun r => Z r t x)‖ ≤ C*‖y-x‖ := by
    obtain ⟨C,hC,hC'⟩ := hTerm i [] l
    obtain ⟨D',hD',hD''⟩ := hList i (commutatorPartitions l)
    refine ⟨C+D',add_nonneg hC hD',fun t x y => ?_⟩
    rw [soundPhysicalDirection,soundPhysicalDirection,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC' t x y) (hD'' t x y))
  choose C hC hBound using hDir
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun t x y => ?_⟩
  rw [soundPhysicalRHS,soundPhysicalRHS,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hBound i t x y)

end ChaplyginBlowup.Acoustic
