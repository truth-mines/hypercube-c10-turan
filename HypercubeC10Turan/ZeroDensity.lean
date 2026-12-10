module

public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fin.VecNotation
public import HypercubeC10Turan.Defs

/-!
# Exact Zero-Density Lemmas for `P₅`-Dirty `Q₃` and `B₅`-Dirty `Q₄` Subcubes

For any `C₁₀`-free subgraph `G ≤ Qₙ`:
1. **`P₅`-dirty `Q₃` subcubes (`card_dirtyOrientedQ3_le`)**:
   An oriented `Q₃` subcube `E` is `P₅`-dirty (`HasP5InQ3 (E.pullback G)`) if `E.pullback G`
   contains a simple length-`5` path connecting the endpoints of a hypercube edge of `Q₃`. Two
   internally direction-disjoint length-`5` paths between the same hypercube edge endpoints `(u, v)`
   in `Qₙ` form a `10`-cycle `C₁₀`; hence the active direction-pair family at each directed edge
   `(u, d₀)` is intersecting of size `≤ 4n`, yielding
   `(dirtyOrientedQ3 G).card ≤ 12 * n ^ 2 * 2 ^ n` (density `O(1/n)` among all `OrientedSubcube 3 n`).
2. **`B₅`-dirty `Q₄` subcubes (`card_b5DirtyOrientedQ4_le`)**:
   An oriented `Q₄` subcube `E` is `B₅`-dirty (`HasB5InQ4 (E.pullback G)`) if `E.pullback G`
   contains a length-`5` bridge path `u - uj - w1 - w2 - vj - v` stepping along a bridge axis `j`,
   traversing the remaining `3` axes, and stepping back along `j`. Two distinct external bridge
   directions on the same `Q₃`-antipodal vertex pair `(U, V)` in `Qₙ` have disjoint internal layers
   and concatenate into a `10`-cycle `C₁₀`; hence `b5DirtyOrientedQ4 G` injects into
   `OrientedSubcube 3 n × QVert 3 × Fin 4`, yielding
   `(b5DirtyOrientedQ4 G).card ≤ 32 * n.descFactorial 3 * 2 ^ (n - 3)` (density `≤ 64 / (n - 3)`).
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC10Turan


/-! ## Part 1: `P₅`-Dirty `Q₃` Subcubes -/

/-- A `Q₃` subgraph `K3` contains a simple length-`5` path between the endpoints of a `Q₃` edge. -/
def HasP5InQ3 (K3 : SimpleGraph (QVert 3)) : Prop :=
  ∃ (f : Fin 6 ↪ QVert 3) (a0 : Fin 3),
    f 5 = flipCoord (f 0) a0 ∧
    K3.Adj (f 0) (f 1) ∧ K3.Adj (f 1) (f 2) ∧
    K3.Adj (f 2) (f 3) ∧ K3.Adj (f 3) (f 4) ∧ K3.Adj (f 4) (f 5)

/-- The two remaining coordinate axes of `Fin 3` in increasing order. -/
def otherTwoAxes3 : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (1, 2)
  | ⟨1, _⟩ => (0, 2)
  | ⟨_, _⟩ => (0, 1)

private lemma otherTwoAxes3_ne (a0 : Fin 3) :
    (otherTwoAxes3 a0).1 ≠ a0 ∧ (otherTwoAxes3 a0).2 ≠ a0 ∧
      (otherTwoAxes3 a0).1 ≠ (otherTwoAxes3 a0).2 := by
  fin_cases a0 <;> decide

private lemma fin3_eq_of_otherTwoAxes3 (a0 i : Fin 3) :
    i = a0 ∨ i = (otherTwoAxes3 a0).1 ∨ i = (otherTwoAxes3 a0).2 := by
  fin_cases a0 <;> fin_cases i <;> decide

/-- Ordered direction pair `(d1, d2)` outside `d0` carrying a length-`5` path in `G` between `u`
and `flipCoord u d0` inside the `{d0, d1, d2}`-subcube through `u`. -/
def IsActiveDirPair {n : ℕ} (G : SimpleGraph (QVert n)) (u : QVert n) (d0 d1 d2 : Fin n) : Prop :=
  d1 ≠ d0 ∧ d2 ≠ d0 ∧ d1 ≠ d2 ∧
  ∃ p : Fin 6 ↪ QVert n,
    p 0 = u ∧ p 5 = flipCoord u d0 ∧
    G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧ G.Adj (p 2) (p 3) ∧
    G.Adj (p 3) (p 4) ∧ G.Adj (p 4) (p 5) ∧
    ∀ (r : Fin 6) (j : Fin n), j ≠ d0 → j ≠ d1 → j ≠ d2 → p r j = u j

private lemma activeDirPair_of_pullback {n : ℕ} {G : SimpleGraph (QVert n)}
    (E : OrientedSubcube 3 n) {f : Fin 6 ↪ QVert 3} {a0 : Fin 3}
    (hf5 : f 5 = flipCoord (f 0) a0)
    (h01 : (E.pullback G).Adj (f 0) (f 1))
    (h12 : (E.pullback G).Adj (f 1) (f 2))
    (h23 : (E.pullback G).Adj (f 2) (f 3))
    (h34 : (E.pullback G).Adj (f 3) (f 4))
    (h45 : (E.pullback G).Adj (f 4) (f 5)) :
    IsActiveDirPair G (E.vertex (f 0)) (E.dirs a0)
      (E.dirs (otherTwoAxes3 a0).1) (E.dirs (otherTwoAxes3 a0).2) := by
  have hne := otherTwoAxes3_ne a0
  refine ⟨fun h => hne.1 (E.dirs.injective h), fun h => hne.2.1 (E.dirs.injective h),
    fun h => hne.2.2 (E.dirs.injective h), ?_⟩
  refine ⟨f.trans ⟨E.vertex, E.vertex_injective⟩, rfl, ?_, h01, h12, h23, h34, h45, ?_⟩
  · change E.vertex (f 5) = flipCoord (E.vertex (f 0)) (E.dirs a0)
    rw [hf5, E.vertex_flip]
  · intro r j hj0 hj1 hj2
    have hall : ∀ i : Fin 3, E.dirs i ≠ j := by
      intro i
      rcases fin3_eq_of_otherTwoAxes3 a0 i with rfl | rfl | rfl
      · exact hj0.symm
      · exact hj1.symm
      · exact hj2.symm
    change E.vertex (f r) j = E.vertex (f 0) j
    rw [E.vertex_other (f r) hall, E.vertex_other (f 0) hall]

private lemma no_disjoint_activeDirPair {n : ℕ} {G : SimpleGraph (QVert n)} (hG : IsC10Free G)
    {u : QVert n} {d0 d1 d2 d3 d4 : Fin n}
    (h12 : IsActiveDirPair G u d0 d1 d2) (h34 : IsActiveDirPair G u d0 d3 d4)
    (hd13 : d1 ≠ d3) (hd14 : d1 ≠ d4) (hd23 : d2 ≠ d3) (hd24 : d2 ≠ d4) : False := by
  rcases h12 with ⟨hd10, hd20, _, p, hp0, hp5, hp01, hp12, hp23, hp34, hp45, hp_out⟩
  rcases h34 with ⟨_, _, _, q, hq0, hq5, hq01, hq12, hq23, hq34, hq45, hq_out⟩
  have hdisj : ∀ (r s : Fin 6), r ≠ 0 → r ≠ 5 → s ≠ 0 → s ≠ 5 → p r ≠ q s := by
    intro r s hr0 hr5 _ _ heq
    have hout_all : ∀ j : Fin n, j ≠ d0 → p r j = u j := by
      intro j hj0
      by_cases hj1 : j = d1
      · rw [hj1, heq]; exact hq_out s d1 hd10 hd13 hd14
      · by_cases hj2 : j = d2
        · rw [hj2, heq]; exact hq_out s d2 hd20 hd23 hd24
        · exact hp_out r j hj0 hj1 hj2
    by_cases hbit : p r d0 = u d0
    · apply hr0
      apply p.injective
      ext j
      rw [hp0]
      by_cases hj : j = d0
      · rw [hj]; exact hbit
      · exact hout_all j hj
    · apply hr5
      apply p.injective
      ext j
      rw [hp5]
      by_cases hj : j = d0
      · rw [hj, flipCoord_apply_self]
        cases h1 : p r d0 <;> cases h2 : u d0 <;> simp_all
      · rw [flipCoord_apply_ne u hj]
        exact hout_all j hj
  let cyc : Fin 10 → QVert n
    | ⟨0, _⟩ => p 0
    | ⟨1, _⟩ => p 1
    | ⟨2, _⟩ => p 2
    | ⟨3, _⟩ => p 3
    | ⟨4, _⟩ => p 4
    | ⟨5, _⟩ => p 5
    | ⟨6, _⟩ => q 4
    | ⟨7, _⟩ => q 3
    | ⟨8, _⟩ => q 2
    | ⟨9, _⟩ => q 1
  have hq0p0 : q 0 = p 0 := hq0.trans hp0.symm
  have hq5p5 : q 5 = p 5 := hq5.trans hp5.symm
  have hinj : Function.Injective cyc := by
    intro a b hab
    by_cases heq_ab : a = b
    · exact heq_ab
    fin_cases a <;> fin_cases b <;> dsimp only [cyc] at hab <;> first
      | exact absurd rfl heq_ab
      | exact absurd (p.injective hab) (by decide)
      | (rw [← hq0p0] at hab; exact absurd (q.injective hab) (by decide))
      | (rw [← hq5p5] at hab; exact absurd (q.injective hab) (by decide))
      | exact absurd (q.injective hab) (by decide)
      | exact absurd hab (hdisj _ _ (by decide) (by decide) (by decide) (by decide))
      | exact absurd hab.symm (hdisj _ _ (by decide) (by decide) (by decide) (by decide))
  apply hG.2
  refine ⟨⟨cyc, hinj⟩, fun k => ?_⟩
  fin_cases k
  · exact hp01
  · exact hp12
  · exact hp23
  · exact hp34
  · exact hp45
  · change G.Adj (p 5) (q 4); rw [← hq5p5]; exact G.adj_symm hq45
  · exact G.adj_symm hq34
  · exact G.adj_symm hq23
  · exact G.adj_symm hq12
  · change G.Adj (q 1) (p 0); rw [← hq0p0]; exact G.adj_symm hq01

/-- Active direction pairs `(d1, d2)` at `(u, d0)` as a `Finset (Fin n × Fin n)`. -/
noncomputable def activeDirPairsFinset {n : ℕ} (G : SimpleGraph (QVert n))
    (u : QVert n) (d0 : Fin n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun pair => IsActiveDirPair G u d0 pair.1 pair.2

private lemma card_activeDirPairs_le {n : ℕ} {G : SimpleGraph (QVert n)} (hG : IsC10Free G)
    (u : QVert n) (d0 : Fin n) :
    (activeDirPairsFinset G u d0).card ≤ 4 * n := by
  classical
  by_cases hemp : (activeDirPairsFinset G u d0).Nonempty
  · obtain ⟨⟨d1, d2⟩, hmem⟩ := hemp
    have h12 : IsActiveDirPair G u d0 d1 d2 := by
      unfold activeDirPairsFinset at hmem
      exact (Finset.mem_filter.mp hmem).2
    let A1 : Finset (Fin n × Fin n) := Finset.univ.image fun y : Fin n => (d1, y)
    let A2 : Finset (Fin n × Fin n) := Finset.univ.image fun y : Fin n => (d2, y)
    let B1 : Finset (Fin n × Fin n) := Finset.univ.image fun x : Fin n => (x, d1)
    let B2 : Finset (Fin n × Fin n) := Finset.univ.image fun x : Fin n => (x, d2)
    have hsub : activeDirPairsFinset G u d0 ⊆ (A1 ∪ A2) ∪ (B1 ∪ B2) := by
      intro ⟨d3, d4⟩ h34m
      have h34 : IsActiveDirPair G u d0 d3 d4 := by
        unfold activeDirPairsFinset at h34m
        exact (Finset.mem_filter.mp h34m).2
      have hhit : d3 = d1 ∨ d3 = d2 ∨ d4 = d1 ∨ d4 = d2 := by
        by_contra hmiss
        push Not at hmiss
        exact no_disjoint_activeDirPair hG h12 h34
          (Ne.symm hmiss.1) (Ne.symm hmiss.2.2.1) (Ne.symm hmiss.2.1) (Ne.symm hmiss.2.2.2)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, A1, A2, B1, B2]
      rcases hhit with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨d4, rfl⟩)
      · exact Or.inl (Or.inr ⟨d4, rfl⟩)
      · exact Or.inr (Or.inl ⟨d3, rfl⟩)
      · exact Or.inr (Or.inr ⟨d3, rfl⟩)
    have hcA1 : A1.card ≤ n := by
      simpa [A1] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun y => (d1, y)))
    have hcA2 : A2.card ≤ n := by
      simpa [A2] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun y => (d2, y)))
    have hcB1 : B1.card ≤ n := by
      simpa [B1] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun x => (x, d1)))
    have hcB2 : B2.card ≤ n := by
      simpa [B2] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun x => (x, d2)))
    have hcu1 : (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le A1 A2
    have hcu2 : (B1 ∪ B2).card ≤ B1.card + B2.card := Finset.card_union_le B1 B2
    have hcu : ((A1 ∪ A2) ∪ (B1 ∪ B2)).card ≤ (A1 ∪ A2).card + (B1 ∪ B2).card :=
      Finset.card_union_le _ _
    have hle := Finset.card_le_card hsub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    omega

/-- The finite set of `P₅`-dirty oriented `Q₃` subcubes of `G` in `Qₙ`. -/
noncomputable def dirtyOrientedQ3 {n : ℕ} (G : SimpleGraph (QVert n)) :
    Finset (OrientedSubcube 3 n) := by
  classical
  exact Finset.univ.filter fun E => HasP5InQ3 (E.pullback G)

/-- Exact zero-density pigeonhole bound for `P₅`-dirty oriented `Q₃` subcubes in a `C₁₀`-free
subgraph `G ≤ Qₙ`: `(dirtyOrientedQ3 G).card ≤ 12 * n ^ 2 * 2 ^ n`. -/
theorem card_dirtyOrientedQ3_le {n : ℕ} {G : SimpleGraph (QVert n)} (hG : IsC10Free G) :
    (dirtyOrientedQ3 G).card ≤ 12 * n ^ 2 * 2 ^ n := by
  classical
  let witness : ∀ E ∈ dirtyOrientedQ3 G,
      (Fin 6 ↪ QVert 3) × Fin 3 := fun E hE =>
    have hP5 : HasP5InQ3 (E.pullback G) := by
      unfold dirtyOrientedQ3 at hE
      exact (Finset.mem_filter.mp hE).2
    (Classical.choose hP5, Classical.choose (Classical.choose_spec hP5))
  let targetSet : Finset (Σ _ : QVert n × Fin n, Fin 3 × (Fin n × Fin n)) :=
    (Finset.univ : Finset (QVert n × Fin n)).sigma fun ud =>
      (Finset.univ : Finset (Fin 3)) ×ˢ activeDirPairsFinset G ud.1 ud.2
  let φ : OrientedSubcube 3 n → Σ _ : QVert n × Fin n, Fin 3 × (Fin n × Fin n) := fun E =>
    if hE : E ∈ dirtyOrientedQ3 G then
      let f := (witness E hE).1
      let a0 := (witness E hE).2
      ⟨(E.vertex (f 0), E.dirs a0),
        (a0, (E.dirs (otherTwoAxes3 a0).1, E.dirs (otherTwoAxes3 a0).2))⟩
    else
      ⟨(E.base, E.dirs 0), (0, (E.dirs 1, E.dirs 2))⟩
  have hmem_target : ∀ E ∈ dirtyOrientedQ3 G, φ E ∈ targetSet := by
    intro E hE
    have hP5 : HasP5InQ3 (E.pullback G) := by
      unfold dirtyOrientedQ3 at hE; exact (Finset.mem_filter.mp hE).2
    have hspec := Classical.choose_spec (Classical.choose_spec hP5)
    have hact := activeDirPair_of_pullback E hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      hspec.2.2.2.2.1 hspec.2.2.2.2.2
    dsimp only [φ, witness]
    simp only [hE, ↓reduceDIte]
    simp only [targetSet, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and,
      activeDirPairsFinset, Finset.mem_filter]
    exact hact
  have hinj : Set.InjOn φ (dirtyOrientedQ3 G : Set _) := by
    intro E1 hE1 E2 hE2 heq
    rw [Finset.mem_coe] at hE1 hE2
    dsimp only [φ] at heq
    simp only [hE1, hE2, ↓reduceDIte] at heq
    have hfst : (E1.vertex ((witness E1 hE1).1 0), E1.dirs (witness E1 hE1).2) =
        (E2.vertex ((witness E2 hE2).1 0), E2.dirs (witness E2 hE2).2) :=
      congrArg Sigma.fst heq
    have hsnd : ((witness E1 hE1).2,
        (E1.dirs (otherTwoAxes3 (witness E1 hE1).2).1, E1.dirs (otherTwoAxes3 (witness E1 hE1).2).2)) =
        ((witness E2 hE2).2,
        (E2.dirs (otherTwoAxes3 (witness E2 hE2).2).1, E2.dirs (otherTwoAxes3 (witness E2 hE2).2).2)) :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have hu_eq : E1.vertex ((witness E1 hE1).1 0) = E2.vertex ((witness E2 hE2).1 0) :=
      congrArg Prod.fst hfst
    have hd0_eq : E1.dirs (witness E1 hE1).2 = E2.dirs (witness E2 hE2).2 :=
      congrArg Prod.snd hfst
    have ha0_eq : (witness E1 hE1).2 = (witness E2 hE2).2 := congrArg Prod.fst hsnd
    have hd1_eq : E1.dirs (otherTwoAxes3 (witness E1 hE1).2).1 =
        E2.dirs (otherTwoAxes3 (witness E2 hE2).2).1 :=
      congrArg (fun x => x.2.1) hsnd
    have hd2_eq : E1.dirs (otherTwoAxes3 (witness E1 hE1).2).2 =
        E2.dirs (otherTwoAxes3 (witness E2 hE2).2).2 :=
      congrArg (fun x => x.2.2) hsnd
    rw [← ha0_eq] at hd0_eq hd1_eq hd2_eq
    have hdirs : E1.dirs = E2.dirs := by
      ext i
      rcases fin3_eq_of_otherTwoAxes3 (witness E1 hE1).2 i with rfl | rfl | rfl
      · exact congrArg Fin.val hd0_eq
      · exact congrArg Fin.val hd1_eq
      · exact congrArg Fin.val hd2_eq
    have hbase : E1.base = E2.base := by
      ext j
      by_cases hj : ∃ i : Fin 3, E1.dirs i = j
      · rcases hj with ⟨i, rfl⟩
        have h2 : E2.dirs i = E1.dirs i := by rw [hdirs]
        rw [E1.base_false i, ← h2, E2.base_false i]
      · push Not at hj
        have hj2 : ∀ i : Fin 3, E2.dirs i ≠ j := by intro i; rw [← hdirs]; exact hj i
        have h1 := E1.vertex_other ((witness E1 hE1).1 0) hj
        have h2 := E2.vertex_other ((witness E2 hE2).1 0) hj2
        rw [← h1, hu_eq, h2]
    exact OrientedSubcube.ext hdirs hbase
  have himg_sub : (dirtyOrientedQ3 G).image φ ⊆ targetSet := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨E, hE, rfl⟩
    exact hmem_target E hE
  calc (dirtyOrientedQ3 G).card
      = ((dirtyOrientedQ3 G).image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ targetSet.card := Finset.card_le_card himg_sub
    _ = ∑ ud : QVert n × Fin n,
          3 * (activeDirPairsFinset G ud.1 ud.2).card := by
        simp only [targetSet, Finset.card_sigma, Finset.card_product, Finset.card_univ,
          Fintype.card_fin]
    _ ≤ ∑ _ud : QVert n × Fin n, 3 * (4 * n) :=
        Finset.sum_le_sum fun ud _ => Nat.mul_le_mul_left 3 (card_activeDirPairs_le hG ud.1 ud.2)
    _ = (2 ^ n * n) * (12 * n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
        ring
    _ = 12 * n ^ 2 * 2 ^ n := by ring

/-! ## Part 2: `B₅`-Dirty `Q₄` Subcubes -/

/-- A `Q₄` subgraph `K4` contains a length-`5` bridge path `u - uj - w1 - w2 - vj - v` stepping out
along bridge axis `j`, traversing the remaining `3` axes `(d0, d1, d2)`, and stepping back along `j`. -/
def HasB5InQ4 (K4 : SimpleGraph (QVert 4)) : Prop :=
  ∃ (j d0 d1 d2 : Fin 4) (u : QVert 4),
    d0 ≠ j ∧ d1 ≠ j ∧ d2 ≠ j ∧ d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
    let uj := flipCoord u j
    let w1 := flipCoord uj d0
    let w2 := flipCoord w1 d1
    let vj := flipCoord w2 d2
    let v := flipCoord vj j
    K4.Adj u uj ∧ K4.Adj uj w1 ∧ K4.Adj w1 w2 ∧ K4.Adj w2 vj ∧ K4.Adj vj v

/-- Order-preserving embedding of `Fin 3` into `Fin 4 \ {j}`. -/
def keepAxes4 (j : Fin 4) : Fin 3 ↪ Fin 4 where
  toFun i := if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
  inj' a b h := by
    ext
    dsimp only at h
    split_ifs at h with ha hb hb <;>
      (have hv := congrArg Fin.val h; dsimp only at hv; omega)

lemma keepAxes4_ne (j : Fin 4) (i : Fin 3) : keepAxes4 j i ≠ j := by
  fin_cases j <;> fin_cases i <;> decide

lemma exists_keepAxes4_of_ne (j k : Fin 4) (h : k ≠ j) : ∃ i : Fin 3, keepAxes4 j i = k := by
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl h | decide

/-- Facet `3`-subcube of `E : OrientedSubcube 4 n` obtained by fixing local axis `j` to `b`. -/
def dropAxisSubcube {n : ℕ} (E : OrientedSubcube 4 n) (j : Fin 4) (b : Bool) :
    OrientedSubcube 3 n where
  dirs := (keepAxes4 j).trans E.dirs
  base := if b then flipCoord E.base (E.dirs j) else E.base
  base_false i := by
    have hne_loc : keepAxes4 j i ≠ j := keepAxes4_ne j i
    have hne : E.dirs (keepAxes4 j i) ≠ E.dirs j := fun h => hne_loc (E.dirs.injective h)
    cases b
    · exact E.base_false (keepAxes4 j i)
    · change flipCoord E.base (E.dirs j) (E.dirs (keepAxes4 j i)) = false
      rw [flipCoord_apply_ne _ hne]
      exact E.base_false (keepAxes4 j i)

private lemma dropAxisSubcube_vertex_eq {n : ℕ} (E : OrientedSubcube 4 n) (j : Fin 4) (u : QVert 4) :
    (dropAxisSubcube E j (u j)).vertex (fun i => u (keepAxes4 j i)) = E.vertex u := by
  ext r
  by_cases h1 : ∃ i : Fin 3, (dropAxisSubcube E j (u j)).dirs i = r
  · rcases h1 with ⟨i, rfl⟩
    rw [(dropAxisSubcube E j (u j)).vertex_dirs]
    change u (keepAxes4 j i) = (E.vertex u) (E.dirs (keepAxes4 j i))
    rw [E.vertex_dirs]
  · push Not at h1
    rw [(dropAxisSubcube E j (u j)).vertex_other _ h1]
    by_cases hj : E.dirs j = r
    · subst hj
      rw [E.vertex_dirs]
      dsimp only [dropAxisSubcube]
      cases huj : u j
      · simp [E.base_false j]
      · simp [flipCoord_apply_self, E.base_false j]
    · have hall4 : ∀ k : Fin 4, E.dirs k ≠ r := by
        intro k
        by_cases hkj : k = j
        · subst hkj; exact hj
        · obtain ⟨i, rfl⟩ := exists_keepAxes4_of_ne j k hkj
          exact h1 i
      rw [E.vertex_other u hall4]
      dsimp only [dropAxisSubcube]
      cases u j
      · simp
      · simp [flipCoord_apply_ne _ (Ne.symm hj)]

private lemma b5_end_eq {j d0 d1 d2 : Fin 4} (u : QVert 4)
    (hd0j : d0 ≠ j) (hd1j : d1 ≠ j) (hd2j : d2 ≠ j)
    (hd01 : d0 ≠ d1) (hd02 : d0 ≠ d2) (hd12 : d1 ≠ d2) :
    flipCoord (flipCoord (flipCoord (flipCoord (flipCoord u j) d0) d1) d2) j =
      fun k => if k = j then u j else !(u k) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [flipCoord_apply_self, flipCoord_apply_ne _ hd2j.symm, flipCoord_apply_ne _ hd1j.symm,
      flipCoord_apply_ne _ hd0j.symm]
  · have hmem : k = d0 ∨ k = d1 ∨ k = d2 := by omega
    rcases hmem with rfl | rfl | rfl
    · simp [hkj, flipCoord_apply_ne _ hkj, flipCoord_apply_ne _ hd02, flipCoord_apply_ne _ hd01,
        flipCoord_apply_self]
    · simp [hkj, flipCoord_apply_ne _ hkj, flipCoord_apply_ne _ hd12, flipCoord_apply_self,
        flipCoord_apply_ne _ hd01.symm]
    · simp [hkj, flipCoord_apply_ne _ hkj, flipCoord_apply_ne _ hd12.symm,
        flipCoord_apply_ne _ hd02.symm, flipCoord_apply_self]

private lemma b5_vertices_distinct {j d0 d1 d2 : Fin 4} (u : QVert 4)
    (hd0j : d0 ≠ j) (hd1j : d1 ≠ j) (hd2j : d2 ≠ j)
    (hd01 : d0 ≠ d1) (hd02 : d0 ≠ d2) (hd12 : d1 ≠ d2) :
    let uj := flipCoord u j
    let w1 := flipCoord uj d0
    let w2 := flipCoord w1 d1
    let vj := flipCoord w2 d2
    let v := flipCoord vj j
    Function.Injective ![u, uj, w1, w2, vj, v] := by
  dsimp only
  intro a b hab
  by_cases heq : a = b
  · exact heq
  have hj := congrFun hab j
  have h0 := congrFun hab d0
  have h1 := congrFun hab d1
  have h2 := congrFun hab d2
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl heq
    | (simp [flipCoord_apply_self, flipCoord_apply_ne,
        hd0j, hd0j.symm, hd1j, hd1j.symm, hd2j, hd2j.symm,
        hd01, hd01.symm, hd02, hd02.symm, hd12, hd12.symm] at hj h0 h1 h2)

/-- The finite set of `B₅`-dirty oriented `Q₄` subcubes of `G` in `Qₙ`. -/
noncomputable def b5DirtyOrientedQ4 {n : ℕ} (G : SimpleGraph (QVert n)) :
    Finset (OrientedSubcube 4 n) := by
  classical
  exact Finset.univ.filter fun E => HasB5InQ4 (E.pullback G)

/-- Exact zero-density pigeonhole bound for `B₅`-dirty oriented `Q₄` subcubes in a `C₁₀`-free
subgraph `G ≤ Qₙ`: `(b5DirtyOrientedQ4 G).card ≤ 32 * n.descFactorial 3 * 2 ^ (n - 3)`. -/
theorem card_b5DirtyOrientedQ4_le {n : ℕ} {G : SimpleGraph (QVert n)} (hG : IsC10Free G) :
    (b5DirtyOrientedQ4 G).card ≤ 32 * n.descFactorial 3 * 2 ^ (n - 3) := by
  classical
  let witnessB5 : ∀ E ∈ b5DirtyOrientedQ4 G,
      Fin 4 × Fin 4 × Fin 4 × Fin 4 × QVert 4 := fun E hE =>
    have hB : HasB5InQ4 (E.pullback G) := by
      unfold b5DirtyOrientedQ4 at hE; exact (Finset.mem_filter.mp hE).2
    let j := Classical.choose hB
    let h1 := Classical.choose_spec hB
    let d0 := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let d1 := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let d2 := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let u := Classical.choose h4
    (j, d0, d1, d2, u)
  let ψ : OrientedSubcube 4 n → OrientedSubcube 3 n × QVert 3 × Fin 4 := fun E =>
    if hE : E ∈ b5DirtyOrientedQ4 G then
      let w := witnessB5 E hE
      let j := w.1
      let u := w.2.2.2.2
      (dropAxisSubcube E j (u j), (fun i => u (keepAxes4 j i), j))
    else
      (dropAxisSubcube E 0 false, (fun _ => false, 0))
  have hinj : Set.InjOn ψ (b5DirtyOrientedQ4 G : Set _) := by
    intro E1 hE1 E2 hE2 heq
    rw [Finset.mem_coe] at hE1 hE2
    dsimp only [ψ] at heq
    simp only [hE1, hE2, ↓reduceDIte] at heq
    set w1 := witnessB5 E1 hE1
    set w2 := witnessB5 E2 hE2
    have hF3 : dropAxisSubcube E1 w1.1 (w1.2.2.2.2 w1.1) =
        dropAxisSubcube E2 w2.1 (w2.2.2.2.2 w2.1) := congrArg Prod.fst heq
    have hx0 : (fun i => w1.2.2.2.2 (keepAxes4 w1.1 i)) =
        (fun i => w2.2.2.2.2 (keepAxes4 w2.1 i)) := congrArg (fun x => x.2.1) heq
    have hj_eq : w1.1 = w2.1 := congrArg (fun x => x.2.2) heq
    set j := w1.1
    set u1 := w1.2.2.2.2
    set u2 := w2.2.2.2.2
    have hB1 : HasB5InQ4 (E1.pullback G) := by
      unfold b5DirtyOrientedQ4 at hE1; exact (Finset.mem_filter.mp hE1).2
    have hs1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec hB1))))
    have hB2 : HasB5InQ4 (E2.pullback G) := by
      unfold b5DirtyOrientedQ4 at hE2; exact (Finset.mem_filter.mp hE2).2
    have hs2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec hB2))))
    set a0 := w1.2.1; set a1 := w1.2.2.1; set a2 := w1.2.2.2.1
    set b0 := w2.2.1; set b1 := w2.2.2.1; set b2 := w2.2.2.2.1
    change a0 ≠ j ∧ a1 ≠ j ∧ a2 ≠ j ∧ a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ _ at hs1
    change b0 ≠ w2.1 ∧ b1 ≠ w2.1 ∧ b2 ≠ w2.1 ∧ b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧ _ at hs2
    -- Endpoints U and V coincide for E1 and E2
    have hU_eq : E1.vertex u1 = E2.vertex u2 := by
      rw [← dropAxisSubcube_vertex_eq E1 j u1, ← dropAxisSubcube_vertex_eq E2 w2.1 u2, hF3, hx0]
    let v1 := flipCoord (flipCoord (flipCoord (flipCoord (flipCoord u1 j) a0) a1) a2) j
    let v2 := flipCoord (flipCoord (flipCoord (flipCoord (flipCoord u2 w2.1) b0) b1) b2) w2.1
    have hv1_fn := b5_end_eq u1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2.1
    have hv2_fn := b5_end_eq u2 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 hs2.2.2.2.2.1 hs2.2.2.2.2.2.1
    have hv1j : v1 j = u1 j := by simp [v1, hv1_fn]
    have hv2j : v2 w2.1 = u2 w2.1 := by simp [v2, hv2_fn]
    have hV_eq : E1.vertex v1 = E2.vertex v2 := by
      rw [← dropAxisSubcube_vertex_eq E1 j v1, ← dropAxisSubcube_vertex_eq E2 w2.1 v2,
        hv1j, hv2j, hF3]
      congr 1
      ext i
      have hne1 := keepAxes4_ne j i
      have hne2 := keepAxes4_ne w2.1 i
      have hx0i := congrFun hx0 i
      simp only [v1, v2, hv1_fn, hv2_fn, hne1, hne2, ↓reduceIte]
      rw [hx0i]
    -- Show E1.dirs j = E2.dirs w2.1 (otherwise their two bridge paths form a C10 in G!)
    have hdj_eq : E1.dirs j = E2.dirs w2.1 := by
      by_contra hdj_ne
      let p1 : Fin 6 → QVert 4 := ![u1, flipCoord u1 j, flipCoord (flipCoord u1 j) a0,
        flipCoord (flipCoord (flipCoord u1 j) a0) a1,
        flipCoord (flipCoord (flipCoord (flipCoord u1 j) a0) a1) a2, v1]
      let p2 : Fin 6 → QVert 4 := ![u2, flipCoord u2 w2.1, flipCoord (flipCoord u2 w2.1) b0,
        flipCoord (flipCoord (flipCoord u2 w2.1) b0) b1,
        flipCoord (flipCoord (flipCoord (flipCoord u2 w2.1) b0) b1) b2, v2]
      have hp1_inj := b5_vertices_distinct u1 hs1.1 hs1.2.1 hs1.2.2.1
        hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2.1
      have hp2_inj := b5_vertices_distinct u2 hs2.1 hs2.2.1 hs2.2.2.1
        hs2.2.2.2.1 hs2.2.2.2.2.1 hs2.2.2.2.2.2.1
      have hdisj : ∀ (r s : Fin 6), r ≠ 0 → r ≠ 5 → s ≠ 0 → s ≠ 5 →
          E1.vertex (p1 r) ≠ E2.vertex (p2 s) := by
        intro r s hr0 hr5 _ _ heq_v
        -- Evaluate both sides at coordinate `E1.dirs j`:
        -- On LHS, `(E1.vertex (p1 r)) (E1.dirs j) = p1 r j = !(u1 j) = !((E1.vertex u1) (E1.dirs j))`
        have hlhs : (E1.vertex (p1 r)) (E1.dirs j) = !((E1.vertex u1) (E1.dirs j)) := by
          rw [E1.vertex_dirs, E1.vertex_dirs]
          fin_cases r
          · exact absurd rfl hr0
          · simp [p1, flipCoord_apply_self]
          · simp [p1, flipCoord_apply_ne _ hs1.1.symm, flipCoord_apply_self]
          · simp [p1, flipCoord_apply_ne _ hs1.2.1.symm, flipCoord_apply_ne _ hs1.1.symm,
              flipCoord_apply_self]
          · simp [p1, flipCoord_apply_ne _ hs1.2.2.1.symm, flipCoord_apply_ne _ hs1.2.1.symm,
              flipCoord_apply_ne _ hs1.1.symm, flipCoord_apply_self]
          · exact absurd rfl hr5
        -- On RHS, `E1.dirs j` is outside `range E2.dirs`!
        have hout2 : ∀ k : Fin 4, E2.dirs k ≠ E1.dirs j := by
          intro k
          by_cases hkw : k = w2.1
          · subst hkw; exact Ne.symm hdj_ne
          · obtain ⟨i, rfl⟩ := exists_keepAxes4_of_ne w2.1 k hkw
            have hdir_f3 : E2.dirs (keepAxes4 w2.1 i) = E1.dirs (keepAxes4 j i) := by
              have := congrArg (fun F => F.dirs i) hF3.symm
              exact this
            rw [hdir_f3]
            exact fun h => keepAxes4_ne j i (E1.dirs.injective h)
        have hrhs : (E2.vertex (p2 s)) (E1.dirs j) = (E1.vertex u1) (E1.dirs j) := by
          rw [hU_eq, E2.vertex_other (p2 s) hout2, E2.vertex_other u2 hout2]
        rw [heq_v, hrhs] at hlhs
        cases hb : (E1.vertex u1) (E1.dirs j) <;> (rw [hb] at hlhs; simp at hlhs)
      let cyc : Fin 10 → QVert n
        | ⟨0, _⟩ => E1.vertex (p1 0)
        | ⟨1, _⟩ => E1.vertex (p1 1)
        | ⟨2, _⟩ => E1.vertex (p1 2)
        | ⟨3, _⟩ => E1.vertex (p1 3)
        | ⟨4, _⟩ => E1.vertex (p1 4)
        | ⟨5, _⟩ => E1.vertex (p1 5)
        | ⟨6, _⟩ => E2.vertex (p2 4)
        | ⟨7, _⟩ => E2.vertex (p2 3)
        | ⟨8, _⟩ => E2.vertex (p2 2)
        | ⟨9, _⟩ => E2.vertex (p2 1)
      have hp20 : E2.vertex (p2 0) = E1.vertex (p1 0) := hU_eq.symm
      have hp25 : E2.vertex (p2 5) = E1.vertex (p1 5) := hV_eq.symm
      have hcyc_inj : Function.Injective cyc := by
        intro a b hab
        by_cases heq_ab : a = b
        · exact heq_ab
        fin_cases a <;> fin_cases b <;> dsimp only [cyc] at hab <;> first
          | exact absurd rfl heq_ab
          | exact absurd (hp1_inj (E1.vertex_injective hab)) (by decide)
          | (rw [← hp20] at hab; exact absurd (hp2_inj (E2.vertex_injective hab)) (by decide))
          | (rw [← hp25] at hab; exact absurd (hp2_inj (E2.vertex_injective hab)) (by decide))
          | exact absurd (hp2_inj (E2.vertex_injective hab)) (by decide)
          | exact absurd hab (hdisj _ _ (by decide) (by decide) (by decide) (by decide))
          | exact absurd hab.symm (hdisj _ _ (by decide) (by decide) (by decide) (by decide))
      apply hG.2
      refine ⟨⟨cyc, hcyc_inj⟩, fun k => ?_⟩
      have hadj1 := hs1.2.2.2.2.2.2
      have hadj2 := hs2.2.2.2.2.2.2
      fin_cases k
      · exact hadj1.1
      · exact hadj1.2.1
      · exact hadj1.2.2.1
      · exact hadj1.2.2.2.1
      · exact hadj1.2.2.2.2
      · change G.Adj (E1.vertex (p1 5)) (E2.vertex (p2 4))
        rw [← hp25]; exact G.adj_symm hadj2.2.2.2.2
      · exact G.adj_symm hadj2.2.2.2.1
      · exact G.adj_symm hadj2.2.2.1
      · exact G.adj_symm hadj2.2.1
      · change G.Adj (E2.vertex (p2 1)) (E1.vertex (p1 0))
        rw [← hp20]; exact G.adj_symm hadj2.1
    -- Now reconstruct E1 = E2 from `hj_eq`, `hdj_eq`, and `hF3`
    have hdirs : E1.dirs = E2.dirs := by
      ext k
      by_cases hkj : k = j
      · subst hkj; rw [hdj_eq, ← hj_eq]
      · obtain ⟨i, rfl⟩ := exists_keepAxes4_of_ne j k hkj
        have h1 : E1.dirs (keepAxes4 j i) = E2.dirs (keepAxes4 w2.1 i) :=
          congrArg (fun F => F.dirs i) hF3
        rw [← hj_eq] at h1
        exact congrArg Fin.val h1
    have hbase : E1.base = E2.base := by
      ext r
      by_cases hr : r = E1.dirs j
      · subst hr
        have h2 : E1.dirs j = E2.dirs j := by rw [hdirs]
        rw [E1.base_false j, h2, E2.base_false j]
      · have hbase_f3 : (dropAxisSubcube E1 j (u1 j)).base r =
            (dropAxisSubcube E2 w2.1 (u2 w2.1)).base r :=
          congrFun (congrArg OrientedSubcube.base hF3) r
        have h1 : (dropAxisSubcube E1 j (u1 j)).base r = E1.base r := by
          dsimp only [dropAxisSubcube]
          cases u1 j
          · rfl
          · simp [flipCoord_apply_ne _ hr]
        have hr2 : r ≠ E2.dirs w2.1 := by rw [← hdj_eq]; exact hr
        have h2 : (dropAxisSubcube E2 w2.1 (u2 w2.1)).base r = E2.base r := by
          dsimp only [dropAxisSubcube]
          cases u2 w2.1
          · rfl
          · simp [flipCoord_apply_ne _ hr2]
        rw [← h1, hbase_f3, h2]
    exact OrientedSubcube.ext hdirs hbase
  calc (b5DirtyOrientedQ4 G).card
      = ((b5DirtyOrientedQ4 G).image ψ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card (OrientedSubcube 3 n × QVert 3 × Fin 4) := rfl
    _ = (n.descFactorial 3 * 2 ^ (n - 3)) * (2 ^ 3 * 4) := by
        rw [Fintype.card_prod, Fintype.card_prod, card_orientedSubcube, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    _ = 32 * n.descFactorial 3 * 2 ^ (n - 3) := by ring

end HypercubeC10Turan
