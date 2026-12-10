module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.NormNum
public import HypercubeC10Turan.Averaging
public import HypercubeC10Turan.ConderLowerBound

/-!
# Headline Upper Bounds on the Hypercube `C₁₀` Edge Turán Density and Negative Resolution of Pejić's Question

Derives finite-`n` and asymptotic `Filter.limsup` bounds for `C₁₀`-free subgraphs of the
`n`-dimensional hypercube `Qₙ` from the exact `Q₄` flag-algebra / Kronecker SDP certificate in
`HypercubeC10Turan.Averaging` together with Conder's `C₆`-free lower bound in
`HypercubeC10Turan.ConderLowerBound`:

* `hypercube_c10_edge_density_le_exact_const`: for every `n ≥ 4` and `C₁₀`-free subgraph `G ≤ Qₙ`,
  `edgeDensity G ≤ 566231 / 2097152 + 123879 / (n - 3)` (where `566231 / 2097152 = 1698693 / 6291456`).
* `hypercube_c10_edge_density_le`: for every `n ≥ 4`, `edgeDensity G ≤ 27 / 100 + 123879 / (n - 3)`.
* `hypercube_c10_edge_density_lt_third`: for every `n ≥ 1955987`, `edgeDensity G < 1 / 3`.
* `hypercube_c10_edge_density_lt_twenty_seven_hundredths`: for every `n ≥ 6494827315204`,
  `edgeDensity G < 27 / 100`.
* `hypercubeTuranDensity_c10_le`: `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`.
* `hypercubeTuranDensity_c6_ge`: `1 / 3 ≤ π_□(C₆)`.
* `pejic_c10_lt_c6_turan_density` and `pejic_c10_ne_c6_turan_density`: `π_□(C₁₀) < π_□(C₆)`,
  negatively resolving Marko Pejić's open question *"Is `π_□(C₁₀) = π_□(C₆)`?"*
  (`arXiv:2608.12237`, Section 4).
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC10Turan


/-- Exact-constant finite-`n` upper bound: for every `n ≥ 4` and every `C₁₀`-free subgraph
`G ≤ Qₙ`, `edgeDensity G ≤ 566231 / 2097152 + 123879 / (n - 3)`. -/
theorem hypercube_c10_edge_density_le_exact_const {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G ≤ (566231 : ℝ) / 2097152 + 123879 / ((n : ℝ) - 3) := by
  have hex := hypercube_c10_edge_density_exact hn hG
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hS2 : (0 : ℝ) < (SCALE_S2 : ℝ) := by unfold SCALE_S2; norm_num
  have hlead : (TARGET_NUM : ℝ) / (DENOM : ℝ) = (566231 : ℝ) / 2097152 := by
    unfold TARGET_NUM DENOM; norm_num
  have hd3_step :
      (8 * (G_DIRTY : ℝ) * (n : ℝ)) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
      (16 * (G_DIRTY : ℝ)) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hg_pos : (0 : ℝ) ≤ (G_DIRTY : ℝ) := by unfold G_DIRTY; norm_num
    have hpoly : (n : ℝ) * ((n : ℝ) - 3) ≤ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
    have hm : 8 * (G_DIRTY : ℝ) * ((n : ℝ) * ((n : ℝ) - 3)) * (SCALE_S2 : ℝ) ≤
        8 * (G_DIRTY : ℝ) * (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (SCALE_S2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (by positivity)) (le_of_lt hS2)
    linarith
  have hd1_step :
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) ≤
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) := by
    apply div_le_div_of_nonneg_left (by unfold D1_INT; norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hS2)
  have hcoeff :
      (16 * (G_DIRTY : ℝ) + (2 * (G_DIRTY : ℝ)) / 3 + (D1_INT : ℝ) + (D2_INT : ℝ)) /
        (SCALE_S2 : ℝ) ≤ 123879 := by
    unfold G_DIRTY D1_INT D2_INT SCALE_S2
    norm_num
  have htail :
      (16 * (G_DIRTY : ℝ)) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
      (2 * (G_DIRTY : ℝ)) / (3 * (SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
      (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) ≤ 123879 / ((n : ℝ) - 3) := by
    have hsum :
        (16 * (G_DIRTY : ℝ)) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
        (2 * (G_DIRTY : ℝ)) / (3 * (SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
        (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
        (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) =
        ((16 * (G_DIRTY : ℝ) + (2 * (G_DIRTY : ℝ)) / 3 + (D1_INT : ℝ) + (D2_INT : ℝ)) /
          (SCALE_S2 : ℝ)) / ((n : ℝ) - 3) := by
      field_simp
    rw [hsum]
    exact div_le_div_of_nonneg_right hcoeff (le_of_lt hn3)
  linarith

/-- Clean rational finite-`n` upper bound: for every `n ≥ 4` and every `C₁₀`-free subgraph `G ≤ Qₙ`,
`edgeDensity G ≤ 27 / 100 + 123879 / (n - 3)`. -/
theorem hypercube_c10_edge_density_le {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G ≤ (27 : ℝ) / 100 + 123879 / ((n : ℝ) - 3) := by
  have h := hypercube_c10_edge_density_le_exact_const hn hG
  linarith

/-- Explicit finite-`n` separation below Conder's `1 / 3` `C₆`-free lower bound: every `C₁₀`-free
subgraph of `Qₙ` with `n ≥ 1955987` satisfies `edgeDensity G < 1 / 3`. -/
theorem hypercube_c10_edge_density_lt_third {n : ℕ} (hn : 1955987 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G < (1 : ℝ) / 3 := by
  have h := hypercube_c10_edge_density_le_exact_const (by omega) hG
  have hnR : (1955987 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have htail : (123879 : ℝ) / ((n : ℝ) - 3) < (1 : ℝ) / 3 - (566231 : ℝ) / 2097152 := by
    have hgap : (1 : ℝ) / 3 - (566231 : ℝ) / 2097152 = (398459 : ℝ) / 6291456 := by norm_num
    rw [hgap, div_lt_div_iff₀ hn3 (by norm_num)]
    linarith
  linarith

/-- Strict finite-`n` bound below `27 / 100 = 0.27`: because `566231 / 2097152 < 27 / 100`, every
`C₁₀`-free subgraph of `Qₙ` with `n ≥ 6494827315204` has `edgeDensity G < 27 / 100`. -/
theorem hypercube_c10_edge_density_lt_twenty_seven_hundredths {n : ℕ} (hn : 6494827315204 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G < (27 : ℝ) / 100 := by
  have h := hypercube_c10_edge_density_le_exact_const (by omega) hG
  have hnR : (6494827315204 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have htail : (123879 : ℝ) / ((n : ℝ) - 3) < (27 : ℝ) / 100 - (566231 : ℝ) / 2097152 := by
    have hgap : (27 : ℝ) / 100 - (566231 : ℝ) / 2097152 = (1 : ℝ) / 52428800 := by norm_num
    rw [hgap, div_lt_div_iff₀ hn3 (by norm_num)]
    linarith
  linarith

/-- Exact-constant `ε`-form asymptotic upper bound `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`. -/
theorem hypercube_c10_asymptotic_exact_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC10Free G →
        edgeDensity G < (566231 : ℝ) / 2097152 + ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((123879 : ℝ) / ε)
  refine ⟨M + 4, fun n hn G _ hG => ?_⟩
  have hle := hypercube_c10_edge_density_le_exact_const (by omega) hG
  have hnM : (M : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hgt : (123879 : ℝ) / ε < (n : ℝ) - 3 := by linarith
  have htail : (123879 : ℝ) / ((n : ℝ) - 3) < ε := by
    rw [div_lt_iff₀ hn3]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  linarith

/-! ## Asymptotic Hypercube Edge Turán Density `π_□` via `Filter.limsup` -/

private lemma edgeDensity_bot (n : ℕ) :
    edgeDensity (⊥ : SimpleGraph (QVert n)) = 0 := by
  unfold edgeDensity edgeCount
  convert zero_div ((n : ℝ) * (2 : ℝ) ^ (n - 1))
  norm_cast
  rw [Finset.card_eq_zero]
  ext e
  simp

private lemma edgeDensity_le_one_of_le_hypercube {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : G ≤ hypercubeGraph n) :
    edgeDensity G ≤ 1 := by
  unfold edgeDensity
  have hden_pos : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [div_le_one hden_pos]
  rw [edgeCount_eq_card_oriented1 hG]
  have hle_card :
      ((Finset.univ.filter fun E : OrientedSubcube 1 n =>
        G.Adj E.base (flipCoord E.base (E.dirs 0))).card : ℕ) ≤
      Fintype.card (OrientedSubcube 1 n) := Finset.card_le_univ _
  rw [card_orientedSubcube, Nat.descFactorial_one] at hle_card
  exact_mod_cast hle_card

private lemma isC10Free_bot (n : ℕ) : IsC10Free (⊥ : SimpleGraph (QVert n)) := by
  refine ⟨bot_le, ?_⟩
  rintro ⟨f, hf⟩
  exact hf 0

private lemma isC6Free_bot (n : ℕ) : IsC6Free (⊥ : SimpleGraph (QVert n)) := by
  refine ⟨bot_le, ?_⟩
  rintro ⟨f, hf⟩
  exact hf 0

private lemma extremalEdgeDensity_bounds
    {P : ∀ {n : ℕ}, SimpleGraph (QVert n) → Prop}
    (hbot : ∀ n : ℕ, P (⊥ : SimpleGraph (QVert n)))
    (hle : ∀ {n : ℕ} {G : SimpleGraph (QVert n)}, P G → G ≤ hypercubeGraph n)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ extremalEdgeDensity P n ∧ extremalEdgeDensity P n ≤ 1 := by
  unfold extremalEdgeDensity
  set S := { d : ℝ | ∃ (G : SimpleGraph (QVert n)) (_ : DecidableRel G.Adj), P G ∧ d = edgeDensity G }
  have hzero : (0 : ℝ) ∈ S := ⟨⊥, inferInstance, hbot n, (edgeDensity_bot n).symm⟩
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro d ⟨G, inst, hPG, rfl⟩
    exact @edgeDensity_le_one_of_le_hypercube n hn G inst (hle hPG)
  exact ⟨le_csSup hbdd hzero, csSup_le ⟨0, hzero⟩ (by
    rintro d ⟨G, inst, hPG, rfl⟩
    exact @edgeDensity_le_one_of_le_hypercube n hn G inst (hle hPG))⟩

/-- Exact-constant upper bound on the asymptotic hypercube `C₁₀` edge Turán density:
`π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`. -/
theorem hypercubeTuranDensity_c10_le :
    hypercubeTuranDensity (@IsC10Free) ≤ (566231 : ℝ) / 2097152 := by
  by_contra hgt
  push Not at hgt
  set ε := (hypercubeTuranDensity (@IsC10Free) - (566231 : ℝ) / 2097152) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨N, hN⟩ := hypercube_c10_asymptotic_exact_bound ε hε
  have hcob : Filter.atTop.IsCoboundedUnder (· ≤ ·) (extremalEdgeDensity (@IsC10Free)) := by
    refine ⟨0, fun b hb => ?_⟩
    rcases Filter.eventually_atTop.mp hb with ⟨M, hM⟩
    have h0 := (extremalEdgeDensity_bounds isC10Free_bot (fun h => h.1)
      (show 1 ≤ max M 1 from le_max_right _ _)).1
    exact le_trans h0 (hM (max M 1) (le_max_left _ _))
  have hev : ∀ᶠ n in Filter.atTop,
      extremalEdgeDensity (@IsC10Free) n ≤ (566231 : ℝ) / 2097152 + ε := by
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
    unfold extremalEdgeDensity
    refine csSup_le ⟨0, ⊥, inferInstance, isC10Free_bot n, (edgeDensity_bot n).symm⟩ ?_
    rintro d ⟨G, inst, hPG, rfl⟩
    exact le_of_lt (@hN n (le_trans (le_max_left _ _) hn) G inst hPG)
  have hlim := Filter.limsup_le_of_le hcob hev
  change hypercubeTuranDensity (@IsC10Free) ≤ _ at hlim
  dsimp only [ε] at hlim
  linarith

/-- Strict upper bound `π_□(C₁₀) < 27 / 100 = 0.27`. -/
theorem hypercubeTuranDensity_c10_lt_twenty_seven_hundredths :
    hypercubeTuranDensity (@IsC10Free) < (27 : ℝ) / 100 := by
  have h := hypercubeTuranDensity_c10_le
  linarith

/-- Conder's lower bound on the asymptotic hypercube `C₆` edge Turán density: `1 / 3 ≤ π_□(C₆)`. -/
theorem hypercubeTuranDensity_c6_ge :
    (1 : ℝ) / 3 ≤ hypercubeTuranDensity (@IsC6Free) := by
  have hbdd : Filter.atTop.IsBoundedUnder (· ≤ ·) (extremalEdgeDensity (@IsC6Free)) := by
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    exact (extremalEdgeDensity_bounds isC6Free_bot (fun h => h.1) hn).2
  apply Filter.le_limsup_of_le hbdd
  intro b hb
  rcases Filter.eventually_atTop.mp hb with ⟨M, hM⟩
  set n := max M 1
  have hn1 : 1 ≤ n := le_max_right _ _
  obtain ⟨G, inst, hG, hdens⟩ := conder_c6_lower_bound hn1
  have hbddS : BddAbove
      { d : ℝ | ∃ (H : SimpleGraph (QVert n)) (_ : DecidableRel H.Adj), IsC6Free H ∧ d = edgeDensity H } := by
    refine ⟨1, ?_⟩
    rintro d ⟨H, instH, hPH, rfl⟩
    exact @edgeDensity_le_one_of_le_hypercube n hn1 H instH hPH.1
  have hle_sup : @edgeDensity n G inst ≤ extremalEdgeDensity (@IsC6Free) n :=
    le_csSup hbddS ⟨G, inst, hG, rfl⟩
  exact le_trans hdens (le_trans hle_sup (hM n (le_max_left _ _)))

/-- Strict separation `π_□(C₁₀) < π_□(C₆)` between the asymptotic edge Turán densities of `C₁₀`
and `C₆` in the hypercube. -/
theorem pejic_c10_lt_c6_turan_density :
    hypercubeTuranDensity (@IsC10Free) < hypercubeTuranDensity (@IsC6Free) := by
  have h10 := hypercubeTuranDensity_c10_le
  have h6 := hypercubeTuranDensity_c6_ge
  linarith

/-- Negative resolution of Marko Pejić's open question (`arXiv:2608.12237`, Section 4):
`π_□(C₁₀) ≠ π_□(C₆)`. -/
theorem pejic_c10_ne_c6_turan_density :
    hypercubeTuranDensity (@IsC10Free) ≠ hypercubeTuranDensity (@IsC6Free) :=
  ne_of_lt pejic_c10_lt_c6_turan_density

end HypercubeC10Turan
