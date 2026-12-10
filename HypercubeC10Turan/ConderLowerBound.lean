module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.IntervalCases
public import HypercubeC10Turan.Defs

/-!
# Conder's 1993 Explicit `C₆`-Free `3`-Coloring of `Qₙ` (`π_e(C₆) ≥ 1/3`)

Formalizes Marston Conder's explicit 3-coloring of the edges of the `n`-dimensional hypercube `Qₙ`
(*Hexagon-free subgraphs of hypercubes*, *Journal of Graph Theory* **17**(4), 477–479, 1993):
coloring each direction-`i` edge `{u, flipCoord u i}` by

  `c(u, i) := (#{j < i | u j = true} - #{j > i | u j = true}) mod 3`,

every color class `conderGraph n c` (`c : Fin 3`) is `C₆`-free (`conderGraph_isC6Free`), the three
color classes partition `E(Qₙ)` (`sum_conderGraph_edgeCount`), and therefore for every `n ≥ 1`
(in particular every `n ≥ 3`) there exists a `C₆`-free subgraph `G ≤ Qₙ` with
`1 / 3 ≤ edgeDensity G` (`conder_c6_lower_bound`).
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC10Turan


/-- Convert a Boolean to `0` or `1` in `ℕ`. -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

/-- Number of `true` coordinates strictly to the left of `i`. -/
def leftOnes {n : ℕ} (u : QVert n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if j < i then bitNat (u j) else 0

/-- Number of `true` coordinates strictly to the right of `i`. -/
def rightOnes {n : ℕ} (u : QVert n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if i < j then bitNat (u j) else 0

/-- Conder's mod-`3` edge color `(leftOnes u i - rightOnes u i) mod 3` written in `ℕ` as
`(leftOnes u i + 2 * rightOnes u i) % 3`. -/
def conderColor {n : ℕ} (u : QVert n) (i : Fin n) : Fin 3 :=
  ⟨(leftOnes u i + 2 * rightOnes u i) % 3, Nat.mod_lt _ (by decide)⟩

lemma leftOnes_flipCoord_self {n : ℕ} (u : QVert n) (i : Fin n) :
    leftOnes (flipCoord u i) i = leftOnes u i := by
  unfold leftOnes
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j < i
  · have hne : j ≠ i := ne_of_lt hj
    simp [hj, flipCoord_apply_ne u hne]
  · simp [hj]

lemma rightOnes_flipCoord_self {n : ℕ} (u : QVert n) (i : Fin n) :
    rightOnes (flipCoord u i) i = rightOnes u i := by
  unfold rightOnes
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : i < j
  · have hne : j ≠ i := ne_of_gt hj
    simp [hj, flipCoord_apply_ne u hne]
  · simp [hj]

lemma conderColor_flipCoord_self {n : ℕ} (u : QVert n) (i : Fin n) :
    conderColor (flipCoord u i) i = conderColor u i := by
  simp only [conderColor, leftOnes_flipCoord_self, rightOnes_flipCoord_self]

/-- Color class `c : Fin 3` of Conder's edge 3-coloring of `Qₙ`. -/
def conderGraph (n : ℕ) (c : Fin 3) : SimpleGraph (QVert n) where
  Adj u v := ∃ i : Fin n, v = flipCoord u i ∧ conderColor u i = c
  symm := ⟨fun u _ ⟨i, h, hc⟩ => ⟨i, by rw [h, flipCoord_flipCoord], by rw [h, conderColor_flipCoord_self, hc]⟩⟩
  loopless := ⟨fun u ⟨i, h, _⟩ => flipCoord_ne_self u i h.symm⟩

instance conderGraph_decidableRel (n : ℕ) (c : Fin 3) : DecidableRel (conderGraph n c).Adj := by
  intro u v
  unfold conderGraph
  dsimp only
  infer_instance

lemma conderGraph_le_hypercube (n : ℕ) (c : Fin 3) : conderGraph n c ≤ hypercubeGraph n := by
  rintro u v ⟨i, h, _⟩
  exact ⟨i, h⟩

/-! ## Local `Q₃` Reduction and `C₆`-Freeness of Every Color Class -/

/-- Pure-`Nat` 3-bit vertex flip on `0..7`: toggle bit `dir ∈ {0, 1, 2}` of `v < 8`. -/
private def flip3Nat (v dir : ℕ) : ℕ :=
  let p := 2 ^ dir
  let b := (v / p) % 2
  if b == 0 then v + p else v - p

/-- Local mod-`3` Conder color on `v < 8` for direction `dir ∈ {0, 1, 2}` and offsets `(o0, o1, o2)`. -/
private def localColor3Nat (o0 o1 o2 v dir : ℕ) : ℕ :=
  let b0 := v % 2
  let b1 := (v / 2) % 2
  let b2 := (v / 4) % 2
  match dir with
  | 0 => (o0 + 2 * b1 + 2 * b2) % 3
  | 1 => (o1 + b0 + 2 * b2) % 3
  | _ => (o2 + b0 + b1) % 3

/-- Pure-`Nat` checker verifying that no simple closed 6-walk in `Q₃` is monochromatic for any
background offset triple `(o0, o1, o2) ∈ {0, 1, 2}³` and target color `0` (absorbing `-c mod 3`
into `(o0, o1, o2)`). -/
private def checkNoMonoC6Local : Bool :=
  (List.range 8).all fun v0 =>
    (List.range 3).all fun a0 =>
      let v1 := flip3Nat v0 a0
      (List.range 3).all fun a1 =>
        let v2 := flip3Nat v1 a1
        if v2 == v0 then true else
        (List.range 3).all fun a2 =>
          let v3 := flip3Nat v2 a2
          if v3 == v0 || v3 == v1 then true else
          (List.range 3).all fun a3 =>
            let v4 := flip3Nat v3 a3
            if v4 == v0 || v4 == v1 || v4 == v2 then true else
            (List.range 3).all fun a4 =>
              let v5 := flip3Nat v4 a4
              if v5 == v0 || v5 == v1 || v5 == v2 || v5 == v3 then true else
              (List.range 3).all fun a5 =>
                let v6 := flip3Nat v5 a5
                if !(v6 == v0) then true else
                (List.range 3).all fun o0 =>
                  (List.range 3).all fun o1 =>
                    (List.range 3).all fun o2 =>
                      !(localColor3Nat o0 o1 o2 v0 a0 == 0 &&
                        localColor3Nat o0 o1 o2 v1 a1 == 0 &&
                        localColor3Nat o0 o1 o2 v2 a2 == 0 &&
                        localColor3Nat o0 o1 o2 v3 a3 == 0 &&
                        localColor3Nat o0 o1 o2 v4 a4 == 0 &&
                        localColor3Nat o0 o1 o2 v5 a5 == 0)

private lemma cert_noMonoC6Local : checkNoMonoC6Local = true := by decide +kernel

private def encodeVert3 (x : QVert 3) : ℕ :=
  bitNat (x 0) + 2 * bitNat (x 1) + 4 * bitNat (x 2)

private lemma encodeVert3_lt (x : QVert 3) : encodeVert3 x < 8 := by
  unfold encodeVert3 bitNat
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

private lemma encodeVert3_inj : Function.Injective encodeVert3 := by
  intro x y h
  unfold encodeVert3 bitNat at h
  ext b
  fin_cases b <;>
    (cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
     cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
     simp_all)

private lemma encodeVert3_flipCoord (x : QVert 3) (b : Fin 3) :
    encodeVert3 (flipCoord x b) = flip3Nat (encodeVert3 x) b.1 := by
  fin_cases b <;>
    (unfold encodeVert3 flip3Nat bitNat flipCoord
     dsimp only
     cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
     simp [Function.update, hx0, hx1, hx2])

private lemma localColor3Nat_encode (o0 o1 o2 : ℕ) (x : QVert 3) (b : Fin 3) :
    localColor3Nat o0 o1 o2 (encodeVert3 x) b.1 =
      match b.1 with
      | 0 => (o0 + 2 * bitNat (x 1) + 2 * bitNat (x 2)) % 3
      | 1 => (o1 + bitNat (x 0) + 2 * bitNat (x 2)) % 3
      | _ => (o2 + bitNat (x 0) + bitNat (x 1)) % 3 := by
  fin_cases b <;>
    (unfold localColor3Nat encodeVert3 bitNat
     dsimp only
     cases x 0 <;> cases x 1 <;> cases x 2 <;> simp)

private lemma bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

private lemma mod3_cancel3 (x u v z : ℕ) (h : (x + u + v) % 3 = z) :
    ((x + 2 * z) % 3 + u + v) % 3 = 0 := by omega

private lemma dir_appears_twice_of_cycle6 {n : ℕ} (f : Fin 6 → QVert n) (d : Fin 6 → Fin n)
    (hstep : ∀ r : Fin 6, f (r + 1) = flipCoord (f r) (d r)) (r1 : Fin 6) :
    ∃ r2 : Fin 6, r2 ≠ r1 ∧ d r2 = d r1 := by
  by_contra hnone
  push Not at hnone
  have hst0 : f 1 = flipCoord (f 0) (d 0) := hstep 0
  have hst1 : f 2 = flipCoord (f 1) (d 1) := hstep 1
  have hst2 : f 3 = flipCoord (f 2) (d 2) := hstep 2
  have hst3 : f 4 = flipCoord (f 3) (d 3) := hstep 3
  have hst4 : f 5 = flipCoord (f 4) (d 4) := hstep 4
  have hst5 : f 0 = flipCoord (f 5) (d 5) := by
    have h50 : (5 : Fin 6) + 1 = 0 := by decide
    simpa [h50] using hstep 5
  fin_cases r1
  · have e0 : f 1 (d 0) = !(f 0 (d 0)) := by rw [hst0, flipCoord_apply_self]
    have e1 : f 2 (d 0) = f 1 (d 0) := by rw [hst1]; exact flipCoord_apply_ne _ (hnone 1 (by decide)).symm
    have e2 : f 3 (d 0) = f 2 (d 0) := by rw [hst2]; exact flipCoord_apply_ne _ (hnone 2 (by decide)).symm
    have e3 : f 4 (d 0) = f 3 (d 0) := by rw [hst3]; exact flipCoord_apply_ne _ (hnone 3 (by decide)).symm
    have e4 : f 5 (d 0) = f 4 (d 0) := by rw [hst4]; exact flipCoord_apply_ne _ (hnone 4 (by decide)).symm
    have e5 : f 0 (d 0) = f 5 (d 0) := by rw [hst5]; exact flipCoord_apply_ne _ (hnone 5 (by decide)).symm
    exact bool_ne_not (f 0 (d 0)) (by conv_lhs => rw [e5, e4, e3, e2, e1, e0])
  · have e0 : f 1 (d 1) = f 0 (d 1) := by rw [hst0]; exact flipCoord_apply_ne _ (hnone 0 (by decide)).symm
    have e1 : f 2 (d 1) = !(f 1 (d 1)) := by rw [hst1, flipCoord_apply_self]
    have e2 : f 3 (d 1) = f 2 (d 1) := by rw [hst2]; exact flipCoord_apply_ne _ (hnone 2 (by decide)).symm
    have e3 : f 4 (d 1) = f 3 (d 1) := by rw [hst3]; exact flipCoord_apply_ne _ (hnone 3 (by decide)).symm
    have e4 : f 5 (d 1) = f 4 (d 1) := by rw [hst4]; exact flipCoord_apply_ne _ (hnone 4 (by decide)).symm
    have e5 : f 0 (d 1) = f 5 (d 1) := by rw [hst5]; exact flipCoord_apply_ne _ (hnone 5 (by decide)).symm
    exact bool_ne_not (f 0 (d 1)) (by conv_lhs => rw [e5, e4, e3, e2, e1, e0])
  · have e0 : f 1 (d 2) = f 0 (d 2) := by rw [hst0]; exact flipCoord_apply_ne _ (hnone 0 (by decide)).symm
    have e1 : f 2 (d 2) = f 1 (d 2) := by rw [hst1]; exact flipCoord_apply_ne _ (hnone 1 (by decide)).symm
    have e2 : f 3 (d 2) = !(f 2 (d 2)) := by rw [hst2, flipCoord_apply_self]
    have e3 : f 4 (d 2) = f 3 (d 2) := by rw [hst3]; exact flipCoord_apply_ne _ (hnone 3 (by decide)).symm
    have e4 : f 5 (d 2) = f 4 (d 2) := by rw [hst4]; exact flipCoord_apply_ne _ (hnone 4 (by decide)).symm
    have e5 : f 0 (d 2) = f 5 (d 2) := by rw [hst5]; exact flipCoord_apply_ne _ (hnone 5 (by decide)).symm
    exact bool_ne_not (f 0 (d 2)) (by conv_lhs => rw [e5, e4, e3, e2, e1, e0])
  · have e0 : f 1 (d 3) = f 0 (d 3) := by rw [hst0]; exact flipCoord_apply_ne _ (hnone 0 (by decide)).symm
    have e1 : f 2 (d 3) = f 1 (d 3) := by rw [hst1]; exact flipCoord_apply_ne _ (hnone 1 (by decide)).symm
    have e2 : f 3 (d 3) = f 2 (d 3) := by rw [hst2]; exact flipCoord_apply_ne _ (hnone 2 (by decide)).symm
    have e3 : f 4 (d 3) = !(f 3 (d 3)) := by rw [hst3, flipCoord_apply_self]
    have e4 : f 5 (d 3) = f 4 (d 3) := by rw [hst4]; exact flipCoord_apply_ne _ (hnone 4 (by decide)).symm
    have e5 : f 0 (d 3) = f 5 (d 3) := by rw [hst5]; exact flipCoord_apply_ne _ (hnone 5 (by decide)).symm
    exact bool_ne_not (f 0 (d 3)) (by conv_lhs => rw [e5, e4, e3, e2, e1, e0])
  · have e0 : f 1 (d 4) = f 0 (d 4) := by rw [hst0]; exact flipCoord_apply_ne _ (hnone 0 (by decide)).symm
    have e1 : f 2 (d 4) = f 1 (d 4) := by rw [hst1]; exact flipCoord_apply_ne _ (hnone 1 (by decide)).symm
    have e2 : f 3 (d 4) = f 2 (d 4) := by rw [hst2]; exact flipCoord_apply_ne _ (hnone 2 (by decide)).symm
    have e3 : f 4 (d 4) = f 3 (d 4) := by rw [hst3]; exact flipCoord_apply_ne _ (hnone 3 (by decide)).symm
    have e4 : f 5 (d 4) = !(f 4 (d 4)) := by rw [hst4, flipCoord_apply_self]
    have e5 : f 0 (d 4) = f 5 (d 4) := by rw [hst5]; exact flipCoord_apply_ne _ (hnone 5 (by decide)).symm
    exact bool_ne_not (f 0 (d 4)) (by conv_lhs => rw [e5, e4, e3, e2, e1, e0])
  · have e0 : f 1 (d 5) = f 0 (d 5) := by rw [hst0]; exact flipCoord_apply_ne _ (hnone 0 (by decide)).symm
    have e1 : f 2 (d 5) = f 1 (d 5) := by rw [hst1]; exact flipCoord_apply_ne _ (hnone 1 (by decide)).symm
    have e2 : f 3 (d 5) = f 2 (d 5) := by rw [hst2]; exact flipCoord_apply_ne _ (hnone 2 (by decide)).symm
    have e3 : f 4 (d 5) = f 3 (d 5) := by rw [hst3]; exact flipCoord_apply_ne _ (hnone 3 (by decide)).symm
    have e4 : f 5 (d 5) = f 4 (d 5) := by rw [hst4]; exact flipCoord_apply_ne _ (hnone 4 (by decide)).symm
    have e5 : f 0 (d 5) = !(f 5 (d 5)) := by rw [hst5, flipCoord_apply_self]
    exact bool_ne_not (f 0 (d 5)) (by conv_lhs => rw [e5, e4, e3, e2, e1, e0])

/-- **Conder (1993)**: every color class `conderGraph n c` of the edge 3-coloring is `C₆`-free. -/
theorem conderGraph_isC6Free (n : ℕ) (c : Fin 3) : IsC6Free (conderGraph n c) := by
  refine ⟨conderGraph_le_hypercube n c, ?_⟩
  rintro ⟨f, hf⟩
  by_cases hn3 : n < 3
  · have hcard := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
    interval_cases n <;> norm_num at hcard
  · push Not at hn3
    classical
    let d : Fin 6 → Fin n := fun r => Classical.choose (hf r)
    have hd_step : ∀ r : Fin 6, f (r + 1) = flipCoord (f r) (d r) := fun r =>
      (Classical.choose_spec (hf r)).1
    have hd_col : ∀ r : Fin 6, conderColor (f r) (d r) = c := fun r =>
      (Classical.choose_spec (hf r)).2
    let S : Finset (Fin n) := Finset.univ.image d
    have hmult : ∀ j ∈ S, 2 ≤ (Finset.univ.filter (fun r : Fin 6 => d r = j)).card := by
      intro j hj
      obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨r2, hr2_ne, hr2_eq⟩ := dir_appears_twice_of_cycle6 f d hd_step r1
      have hsub : ({r1, r2} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun r : Fin 6 => d r = d r1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨Finset.mem_univ _, rfl⟩
        · exact ⟨Finset.mem_univ _, hr2_eq⟩
      calc 2 = ({r1, r2} : Finset (Fin 6)).card := (Finset.card_pair hr2_ne.symm).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hScard : S.card ≤ 3 := by
      have hsum : ∑ j ∈ S, (Finset.univ.filter (fun r : Fin 6 => d r = j)).card = 6 := by
        have := Finset.card_eq_sum_card_image d (Finset.univ : Finset (Fin 6))
        rw [Finset.card_fin] at this
        exact this.symm
      have h2le : 2 * S.card ≤ ∑ j ∈ S, (Finset.univ.filter (fun r : Fin 6 => d r = j)).card := by
        calc 2 * S.card = ∑ _ ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum hmult
      omega
    have hn_card : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn3
    obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hScard hn_card
    let emb : Fin 3 ↪o Fin n := T.orderEmbOfFin hTcard
    have hemb_mem : ∀ b : Fin 3, emb b ∈ T := fun b => T.orderEmbOfFin_mem hTcard b
    have hT_eq : T = {emb 0, emb 1, emb 2} := by
      ext j
      constructor
      · intro hj
        have hmem_range : j ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin T hTcard]; exact hj
        rcases hmem_range with ⟨b, rfl⟩
        fin_cases b <;> simp
      · intro hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> exact hemb_mem _
    have hconst_out : ∀ j : Fin n, j ∉ T → ∀ r : Fin 6, f r j = f 0 j := by
      intro j hjT r
      have hne_d : ∀ s : Fin 6, d s ≠ j := by
        intro s hs
        apply hjT
        exact hST (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩)
      have hst : ∀ s : Fin 6, f (s + 1) j = f s j := fun s => by
        rw [hd_step s, flipCoord_apply_ne _ (hne_d s).symm]
      fin_cases r
      · rfl
      · exact hst 0
      · exact (hst 1).trans (hst 0)
      · exact (hst 2).trans ((hst 1).trans (hst 0))
      · exact (hst 3).trans ((hst 2).trans ((hst 1).trans (hst 0)))
      · exact (hst 4).trans ((hst 3).trans ((hst 2).trans ((hst 1).trans (hst 0))))
    let π : QVert n → QVert 3 := fun v b => v (emb b)
    have hdir_in_T : ∀ r : Fin 6, ∃ b : Fin 3, emb b = d r := by
      intro r
      have hmem : d r ∈ T := hST (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
      rw [hT_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1 | h2
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, h2.symm⟩
    let a : Fin 6 → Fin 3 := fun r => Classical.choose (hdir_in_T r)
    have ha_eq : ∀ r : Fin 6, emb (a r) = d r := fun r => Classical.choose_spec (hdir_in_T r)
    have hπ_step : ∀ r : Fin 6, π (f (r + 1)) = flipCoord (π (f r)) (a r) := by
      intro r
      ext b
      change f (r + 1) (emb b) = flipCoord (π (f r)) (a r) b
      rw [hd_step r, ← ha_eq r]
      by_cases hb : b = a r
      · subst hb; simp [π, flipCoord_apply_self]
      · have hne : emb b ≠ emb (a r) := fun h => hb (emb.injective h)
        rw [flipCoord_apply_ne _ hne, flipCoord_apply_ne _ hb]
    have hπ_inj : Function.Injective (fun r : Fin 6 => encodeVert3 (π (f r))) := by
      intro r1 r2 heq
      have hπeq := encodeVert3_inj heq
      apply f.injective
      ext j
      by_cases hj : j ∈ T
      · rw [hT_eq] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact congrFun hπeq 0
        · exact congrFun hπeq 1
        · exact congrFun hπeq 2
      · rw [hconst_out j hj r1, hconst_out j hj r2]
    let bgLeft : Fin 3 → ℕ := fun b =>
      ∑ j ∈ Finset.univ \ T, if j < emb b then bitNat (f 0 j) else 0
    let bgRight : Fin 3 → ℕ := fun b =>
      ∑ j ∈ Finset.univ \ T, if emb b < j then bitNat (f 0 j) else 0
    let o : Fin 3 → ℕ := fun b => (bgLeft b + 2 * bgRight b + 2 * c.1) % 3
    have h01 : emb 0 < emb 1 := emb.lt_iff_lt.mpr (by decide)
    have h12 : emb 1 < emb 2 := emb.lt_iff_lt.mpr (by decide)
    have h02 : emb 0 < emb 2 := emb.lt_iff_lt.mpr (by decide)
    have hne01 : emb 0 ≠ emb 1 := ne_of_lt h01
    have hne02 : emb 0 ≠ emb 2 := ne_of_lt h02
    have hne12 : emb 1 ≠ emb 2 := ne_of_lt h12
    have hsplit_left : ∀ (r : Fin 6) (b : Fin 3),
        leftOnes (f r) (emb b) = bgLeft b + ∑ j ∈ T, if j < emb b then bitNat (f r j) else 0 := by
      intro r b
      unfold leftOnes
      rw [← Finset.sum_sdiff (Finset.subset_univ T)]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
      rw [hconst_out j hjT r]
    have hsplit_right : ∀ (r : Fin 6) (b : Fin 3),
        rightOnes (f r) (emb b) = bgRight b + ∑ j ∈ T, if emb b < j then bitNat (f r j) else 0 := by
      intro r b
      unfold rightOnes
      rw [← Finset.sum_sdiff (Finset.subset_univ T)]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
      rw [hconst_out j hjT r]
    have hsumT : ∀ g : Fin n → ℕ, ∑ j ∈ T, g j = g (emb 0) + g (emb 1) + g (emb 2) := by
      intro g
      rw [hT_eq, Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
      ring
    have hloc_aux : ∀ (r : Fin 6) (ar : Fin 3),
        (conderColor (f r) (emb ar)).1 = c.1 →
        localColor3Nat (o 0) (o 1) (o 2) (encodeVert3 (π (f r))) ar.1 = 0 := by
      intro r ar hcr
      rw [localColor3Nat_encode]
      unfold conderColor at hcr
      dsimp only at hcr
      rw [hsplit_left r ar, hsplit_right r ar, hsumT, hsumT] at hcr
      rcases ar with ⟨av, ah⟩
      interval_cases av
      · have hfin : (⟨0, ah⟩ : Fin 3) = 0 := rfl
        rw [hfin] at hcr ⊢
        simp [emb.lt_iff_lt, o, π] at hcr ⊢
        exact mod3_cancel3 (bgLeft 0 + 2 * bgRight 0)
          (2 * bitNat (f r (emb 1))) (2 * bitNat (f r (emb 2))) c.1 (by omega)
      · have hfin : (⟨1, ah⟩ : Fin 3) = 1 := rfl
        rw [hfin] at hcr ⊢
        simp [emb.lt_iff_lt, o, π] at hcr ⊢
        exact mod3_cancel3 (bgLeft 1 + 2 * bgRight 1)
          (bitNat (f r (emb 0))) (2 * bitNat (f r (emb 2))) c.1 (by omega)
      · have hfin : (⟨2, ah⟩ : Fin 3) = 2 := rfl
        rw [hfin] at hcr ⊢
        simp [emb.lt_iff_lt, o, π] at hcr ⊢
        exact mod3_cancel3 (bgLeft 2 + 2 * bgRight 2)
          (bitNat (f r (emb 0))) (bitNat (f r (emb 1))) c.1 (by omega)
    have hloc0 : ∀ r : Fin 6,
        localColor3Nat (o 0) (o 1) (o 2) (encodeVert3 (π (f r))) (a r).1 = 0 := fun r =>
      hloc_aux r (a r) (by rw [ha_eq r, hd_col r])
    have hs0 : flip3Nat (encodeVert3 (π (f 0))) (a 0).1 = encodeVert3 (π (f 1)) := by
      rw [← encodeVert3_flipCoord, ← hπ_step 0]; rfl
    have hs1 : flip3Nat (encodeVert3 (π (f 1))) (a 1).1 = encodeVert3 (π (f 2)) := by
      rw [← encodeVert3_flipCoord, ← hπ_step 1]; rfl
    have hs2 : flip3Nat (encodeVert3 (π (f 2))) (a 2).1 = encodeVert3 (π (f 3)) := by
      rw [← encodeVert3_flipCoord, ← hπ_step 2]; rfl
    have hs3 : flip3Nat (encodeVert3 (π (f 3))) (a 3).1 = encodeVert3 (π (f 4)) := by
      rw [← encodeVert3_flipCoord, ← hπ_step 3]; rfl
    have hs4 : flip3Nat (encodeVert3 (π (f 4))) (a 4).1 = encodeVert3 (π (f 5)) := by
      rw [← encodeVert3_flipCoord, ← hπ_step 4]; rfl
    have hs5 : flip3Nat (encodeVert3 (π (f 5))) (a 5).1 = encodeVert3 (π (f 0)) := by
      have h50_fin : (5 : Fin 6) + 1 = 0 := by decide
      have hstep5 := hπ_step 5; rw [h50_fin] at hstep5
      rw [← encodeVert3_flipCoord, ← hstep5]
    have hcert := cert_noMonoC6Local
    unfold checkNoMonoC6Local at hcert
    rw [List.all_eq_true] at hcert
    have h0 := hcert (encodeVert3 (π (f 0))) (List.mem_range.mpr (encodeVert3_lt _))
    rw [List.all_eq_true] at h0
    have h1 := h0 (a 0).1 (List.mem_range.mpr (a 0).2)
    simp only [hs0, List.all_eq_true] at h1
    have h2 := h1 (a 1).1 (List.mem_range.mpr (a 1).2)
    have hne20 : (encodeVert3 (π (f 2)) == encodeVert3 (π (f 0))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    simp only [hs1, hne20, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h2
    have h3 := h2 (a 2).1 (List.mem_range.mpr (a 2).2)
    have hne30 : (encodeVert3 (π (f 3)) == encodeVert3 (π (f 0))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    have hne31 : (encodeVert3 (π (f 3)) == encodeVert3 (π (f 1))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    simp only [hs2, hne30, hne31, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h3
    have h4 := h3 (a 3).1 (List.mem_range.mpr (a 3).2)
    have hne40 : (encodeVert3 (π (f 4)) == encodeVert3 (π (f 0))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    have hne41 : (encodeVert3 (π (f 4)) == encodeVert3 (π (f 1))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    have hne42 : (encodeVert3 (π (f 4)) == encodeVert3 (π (f 2))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    simp only [hs3, hne40, hne41, hne42, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true] at h4
    have h5 := h4 (a 4).1 (List.mem_range.mpr (a 4).2)
    have hne50 : (encodeVert3 (π (f 5)) == encodeVert3 (π (f 0))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    have hne51 : (encodeVert3 (π (f 5)) == encodeVert3 (π (f 1))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    have hne52 : (encodeVert3 (π (f 5)) == encodeVert3 (π (f 2))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    have hne53 : (encodeVert3 (π (f 5)) == encodeVert3 (π (f 3))) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (hπ_inj h) (by decide)
    simp only [hs4, hne50, hne51, hne52, hne53, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true] at h5
    have h6 := h5 (a 5).1 (List.mem_range.mpr (a 5).2)
    have heq60 : (encodeVert3 (π (f 0)) == encodeVert3 (π (f 0))) = true := beq_self_eq_true _
    simp only [hs5, heq60, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h6
    have ho2 := h6 (o 0) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      (o 1) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      (o 2) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [hloc0 0, hloc0 1, hloc0 2, hloc0 3, hloc0 4, hloc0 5] at ho2
    simp at ho2

/-! ## Edge Partition of `Qₙ` and Density Lower Bound `≥ 1/3` -/

/-- Exact partition of `E(Qₙ)` across the 3 `C₆`-free color classes:
`∑ c : Fin 3, edgeCount (conderGraph n c) = n * 2 ^ (n - 1)`. -/
theorem sum_conderGraph_edgeCount (n : ℕ) :
    ∑ c : Fin 3, edgeCount (conderGraph n c) = n * 2 ^ (n - 1) := by
  have heq : ∀ c : Fin 3,
      edgeCount (conderGraph n c) =
        (Finset.univ.filter (fun E : OrientedSubcube 1 n =>
          conderColor E.base (E.dirs 0) = c)).card := by
    intro c
    rw [edgeCount_eq_card_oriented1 (conderGraph_le_hypercube n c)]
    have hfin :
        Finset.univ.filter (fun E : OrientedSubcube 1 n =>
          (conderGraph n c).Adj E.base (flipCoord E.base (E.dirs 0))) =
        Finset.univ.filter (fun E : OrientedSubcube 1 n =>
          conderColor E.base (E.dirs 0) = c) := by
      ext E
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, conderGraph]
      constructor
      · rintro ⟨i, hi, hcol⟩
        have hid : i = E.dirs 0 := flipCoord_unique hi rfl
        subst hid; exact hcol
      · intro hcol
        exact ⟨E.dirs 0, rfl, hcol⟩
    rw [hfin]
  simp_rw [heq]
  have hpart := Finset.card_eq_sum_card_image
    (fun E : OrientedSubcube 1 n => conderColor E.base (E.dirs 0)) Finset.univ
  have hsub : Finset.univ.image (fun E : OrientedSubcube 1 n => conderColor E.base (E.dirs 0)) ⊆
      (Finset.univ : Finset (Fin 3)) := Finset.subset_univ _
  have hzero : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
      c ∉ Finset.univ.image (fun E : OrientedSubcube 1 n => conderColor E.base (E.dirs 0)) →
      (Finset.univ.filter (fun E : OrientedSubcube 1 n => conderColor E.base (E.dirs 0) = c)).card = 0 := by
    intro c _ hnot
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro E hE hEq
    exact hnot (Finset.mem_image.mpr ⟨E, hE, hEq⟩)
  rw [← Finset.sum_subset hsub hzero, ← hpart, Finset.card_univ, card_orientedSubcube,
    Nat.descFactorial_one]

/-- **Conder's Lower Bound (`1993`)**: for every `n ≥ 1` (and in particular every `n ≥ 3`),
there exists a `C₆`-free subgraph `G ≤ Qₙ` with `1 / 3 ≤ edgeDensity G`. -/
theorem conder_c6_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G : SimpleGraph (QVert n)) (_ : DecidableRel G.Adj),
      IsC6Free G ∧ (1 : ℝ) / 3 ≤ edgeDensity G := by
  have hsum := sum_conderGraph_edgeCount n
  have hex : ∃ c : Fin 3, n * 2 ^ (n - 1) ≤ 3 * edgeCount (conderGraph n c) := by
    by_contra hlt
    push Not at hlt
    have h0 := hlt 0
    have h1 := hlt 1
    have h2 := hlt 2
    rw [Fin.sum_univ_three] at hsum
    omega
  rcases hex with ⟨c, hc⟩
  refine ⟨conderGraph n c, inferInstance, conderGraph_isC6Free n c, ?_⟩
  unfold edgeDensity
  have hden_pos : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden_pos]
  have hcR : ((n * 2 ^ (n - 1) : ℕ) : ℝ) ≤ ((3 * edgeCount (conderGraph n c) : ℕ) : ℝ) := by
    exact_mod_cast hc
  push_cast at hcR
  linarith

end HypercubeC10Turan
