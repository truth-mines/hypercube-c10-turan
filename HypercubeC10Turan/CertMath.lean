module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import HypercubeC10Turan.KroneckerSDP.Sound
public import HypercubeC10Turan.CertU2Check
public import HypercubeC10Turan.CertTablesCheck

/-!
# Algebraic & Kronecker Soundness for the Clean-`Q₄` Hypercube `C₁₀` Certificate

Connects the pure-kernel `decide +kernel` certificates in `CertU2Check.lean`,
`CertTablesCheck.lean`, and the 14 graph-invariant branch-and-bound shards to exact mathematical
properties of:
* `M2` (`Q₂ → Q₃` Gram matrix across all 6 `Q₂` isomorphism types): Kronecker recovery
  (`kdotPartsFast_spec`), additive upper bounds `M2(a, b) ≤ u2(a) + u2(b)`, diagonal/off-diagonal
  bounds `M2 ≤ D2_INT`, and full `Aut(Q₂)` invariance (`M2_autQ2_inv`).
* `M1` (`Q₁ → Q₂` rank-4 Gram matrix): symmetry, `ℤ₂` reversal invariance (`M1_swapExt3`), and
  diagonal/off-diagonal bounds `M1 ≤ D1_INT`.
* `psiQ4`: exact 8-facet + 24-pairing score, additive upper bound (`q4_ub_bound`), and complete
  soundness of `checkTightLeaf`, `checkOnePair` (with `vXMin..vZMax` bitmask pre-filters and
  `hasAnyB5` fallback), `checkAllHi`, and `checkAllP`.
-/

set_option autoImplicit false
set_option maxRecDepth 2000

@[expose] public section

namespace HypercubeC10Turan

/-! ## Pure-`Nat` Arithmetic and Bitwise-Free Mask Helpers -/

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private lemma nat_ble_eq_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h

private lemma nat_blt_eq_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h

private lemma nat_beq_eq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h

private lemma nat_beq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl

lemma bit_eq (m i : ℕ) : bit m i = (m / 2 ^ i) % 2 := rfl

lemma bit_le_one (m i : ℕ) : bit m i ≤ 1 := by
  rw [bit_eq]; omega

lemma bit_lt_two (m i : ℕ) : bit m i < 2 := by
  rw [bit_eq]; omega

lemma bit_add_pow_of_bit_zero {b x y : ℕ} (hbx : bit b x = 0) :
    bit (2 ^ x + b) y = if y = x then 1 else bit b y := by
  rw [bit_eq] at hbx
  have hpow_pos : ∀ k : ℕ, 0 < 2 ^ k := fun k => pow_pos (by decide) k
  split_ifs with hy
  · subst hy
    rw [bit_eq]
    have h1 : 2 ^ y + b = 2 ^ y * 1 + b := by ring
    rw [h1, Nat.mul_add_div (hpow_pos y)]
    omega
  · rw [bit_eq, bit_eq]
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hsub : x = y + (x - y) := by omega
      have hmul : 2 ^ x + b = 2 ^ y * 2 ^ (x - y) + b := by
        conv_lhs => rw [hsub, pow_add]
      rw [hmul, Nat.mul_add_div (hpow_pos y)]
      have heven : 2 ^ (x - y) % 2 = 0 := by
        have : x - y = (x - y - 1) + 1 := by omega
        rw [this, pow_succ]; omega
      omega
    · have hb_decomp : b = b % 2 ^ x + (b / 2 ^ (x + 1)) * 2 ^ (x + 1) := by
        have h1 : b = b % 2 ^ x + 2 ^ x * (b / 2 ^ x) := (Nat.mod_add_div b (2 ^ x)).symm
        have h2 : b / 2 ^ x = 2 * (b / 2 ^ (x + 1)) := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
          omega
        calc b = b % 2 ^ x + 2 ^ x * (b / 2 ^ x) := h1
          _ = b % 2 ^ x + 2 ^ x * (2 * (b / 2 ^ (x + 1))) := by rw [h2]
          _ = b % 2 ^ x + (b / 2 ^ (x + 1)) * 2 ^ (x + 1) := by rw [pow_succ]; ring
      have hlt_pow : 2 ^ x + b % 2 ^ x < 2 ^ (x + 1) := by
        have hmod : b % 2 ^ x < 2 ^ x := Nat.mod_lt _ (hpow_pos x)
        rw [pow_succ]; omega
      have hsub : y = (x + 1) + (y - (x + 1)) := by omega
      have hdiv_lhs : (2 ^ x + b) / 2 ^ y = (b / 2 ^ (x + 1)) / 2 ^ (y - (x + 1)) := by
        conv_lhs => rw [hsub, pow_add, ← Nat.div_div_eq_div_mul]
        have h1 : (2 ^ x + b) / 2 ^ (x + 1) = b / 2 ^ (x + 1) := by
          conv_lhs => rw [hb_decomp]
          have : 2 ^ x + (b % 2 ^ x + b / 2 ^ (x + 1) * 2 ^ (x + 1)) =
              (2 ^ x + b % 2 ^ x) + b / 2 ^ (x + 1) * 2 ^ (x + 1) := by ring
          rw [this, Nat.add_mul_div_right _ _ (hpow_pos (x + 1)),
            Nat.div_eq_of_lt hlt_pow, Nat.zero_add]
        rw [h1]
      have hdiv_rhs : b / 2 ^ y = (b / 2 ^ (x + 1)) / 2 ^ (y - (x + 1)) := by
        conv_lhs => rw [hsub, pow_add, ← Nat.div_div_eq_div_mul]
      rw [hdiv_lhs, hdiv_rhs]

lemma bit_mkBitset (xs : List ℕ) (y : ℕ) :
    bit (mkBitset xs) y = if y ∈ xs then 1 else 0 := by
  induction xs generalizing y with
  | nil => simp [mkBitset, bit_eq]
  | cons x rest ih =>
    unfold mkBitset
    dsimp only
    by_cases hmem : x ∈ rest
    · have hbx : bit (mkBitset rest) x = 1 := by rw [ih x, ite_eq_left hmem]
      rw [hbx, nat_beq_self 1, ite_eq_left rfl, ih y]
      by_cases hyx : y = x
      · subst hyx; simp [hmem]
      · simp [hyx]
    · have hbx : bit (mkBitset rest) x = 0 := by rw [ih x, ite_eq_right hmem]
      have hbf : Nat.beq (bit (mkBitset rest) x) 1 = false := by rw [hbx]; rfl
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte, nat_add_eq, nat_pow_eq]
      rw [bit_add_pow_of_bit_zero hbx, ih y]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]

lemma extractMaskGo_mul (m p : ℕ) (es : List ℕ) :
    extractMaskGo m p es = p * extractMaskGo m 1 es := by
  induction es generalizing p with
  | nil => simp [extractMaskGo]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq]
    rw [ih (p * 2), ih 2]
    ring

lemma extractMask_lt (m : ℕ) (es : List ℕ) : extractMask m es < 2 ^ es.length := by
  unfold extractMask
  induction es with
  | nil => simp [extractMaskGo]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq, List.length_cons, pow_succ']
    rw [extractMaskGo_mul m 2 rest]
    have hb : bit m e ≤ 1 := bit_le_one m e
    omega

lemma extractMask_eq_sum (m : ℕ) (es : List ℕ) :
    extractMask m es = ∑ k : Fin es.length, bit m (es.getD k.1 0) * 2 ^ k.1 := by
  unfold extractMask
  induction es with
  | nil => simp [extractMaskGo]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq, mul_one, List.length_cons]
    rw [extractMaskGo_mul m 2 rest, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero,
      Fin.val_succ, List.getD_cons_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring

lemma bit_extractMask (m : ℕ) (es : List ℕ) (k : ℕ) :
    bit (extractMask m es) k = if k < es.length then bit m (es.getD k 0) else 0 := by
  unfold extractMask
  induction es generalizing k with
  | nil => simp [extractMaskGo, bit_eq]
  | cons e rest ih =>
    simp only [extractMaskGo, nat_add_eq, nat_mul_eq, mul_one, List.length_cons]
    rw [extractMaskGo_mul m 2 rest]
    cases k with
    | zero =>
      simp only [bit_eq, pow_zero, Nat.div_one, Nat.zero_lt_succ, ite_true, List.getD_cons_zero]
      have hb := bit_lt_two m e
      omega
    | succ k' =>
      have hdiv : (bit m e + 2 * extractMaskGo m 1 rest) / 2 ^ (k' + 1) =
          extractMaskGo m 1 rest / 2 ^ k' := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hb := bit_lt_two m e
        have h1 : (bit m e + 2 * extractMaskGo m 1 rest) / 2 = extractMaskGo m 1 rest := by omega
        rw [h1]
      rw [bit_eq, hdiv, ← bit_eq, ih k']
      simp

lemma popcountN_eq_sum_bit (len m : ℕ) :
    popcountN len m = ∑ i : Fin len, bit m i.1 := by
  induction len generalizing m with
  | zero => simp [popcountN]
  | succ len ih =>
    simp only [popcountN, nat_add_eq, nat_mod_eq, nat_div_eq]
    rw [ih (m / 2), Fin.sum_univ_succ]
    congr 1
    · simp [bit_eq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [bit_eq, pow_succ', Nat.div_div_eq_div_mul]

lemma popcountN_le (len m : ℕ) : popcountN len m ≤ len := by
  rw [popcountN_eq_sum_bit]
  calc ∑ i : Fin len, bit m i.1
      ≤ ∑ _i : Fin len, 1 := Finset.sum_le_sum fun i _ => bit_le_one m i.1
    _ = len := by simp

lemma popcountList_eq_sum_bit (m : ℕ) (es : List ℕ) :
    popcountList m es = ∑ i : Fin es.length, bit m (es.getD i.1 0) := by
  induction es with
  | nil => simp [popcountList]
  | cons e rest ih =>
    simp only [popcountList, nat_add_eq, List.length_cons]
    rw [ih, Fin.sum_univ_succ]
    simp

lemma sideContrib_eq_sum (m : ℕ) (pairs : List (ℕ × ℕ)) :
    sideContrib m pairs = ∑ i : Fin pairs.length,
      bit m (pairs.getD i.1 (0, 0)).1 * 2 ^ (pairs.getD i.1 (0, 0)).2 := by
  induction pairs with
  | nil => simp [sideContrib]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [sideContrib, nat_add_eq, nat_mul_eq, nat_pow_eq, List.length_cons]
    rw [ih, Fin.sum_univ_succ]
    simp

lemma permMaskGo_eq_sum (m : ℕ) (idx : ℕ) (ep : List ℕ) :
    permMaskGo m idx ep =
      ∑ i : Fin ep.length, bit m (idx + i.1) * 2 ^ (ep.getD i.1 0) := by
  induction ep generalizing idx with
  | nil => simp [permMaskGo]
  | cons ni rest ih =>
    simp only [permMaskGo, nat_add_eq, nat_mul_eq, nat_pow_eq, List.length_cons]
    rw [ih (idx + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i.1]

lemma permMask_eq_sum (m : ℕ) (ep : List ℕ) :
    permMask m ep = ∑ i : Fin ep.length, bit m i.1 * 2 ^ (ep.getD i.1 0) := by
  unfold permMask
  simpa using permMaskGo_eq_sum m 0 ep

lemma sum_bit_mul_pow_eq_bit (n : ℕ) (f : Fin n → ℕ) (hf : ∀ i, f i < 2) (k : ℕ) :
    bit (∑ i : Fin n, f i * 2 ^ i.1) k = if h : k < n then f ⟨k, h⟩ else 0 := by
  induction n generalizing k with
  | zero => simp [bit_eq]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hshift : ∑ i : Fin n, f i.succ * 2 ^ (i.1 + 1) =
        2 * ∑ i : Fin n, f i.succ * 2 ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hshift]
    set S := ∑ i : Fin n, f i.succ * 2 ^ i.1
    cases k with
    | zero =>
      simp only [bit_eq, pow_zero, Nat.div_one, Nat.zero_lt_succ, dite_true]
      have h0 : f 0 < 2 := hf 0
      change (f 0 + 2 * S) % 2 = f 0
      omega
    | succ k' =>
      have h0 : f 0 < 2 := hf 0
      have hdiv : (f 0 + 2 * S) / 2 ^ (k' + 1) = S / 2 ^ k' := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h1 : (f 0 + 2 * S) / 2 = S := by omega
        rw [h1]
      rw [bit_eq, hdiv, ← bit_eq, ih (fun i => f i.succ) (fun i => hf i.succ) k']
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl

lemma sum_bit_mul_pow_lt (n : ℕ) (f : Fin n → ℕ) (hf : ∀ i, f i < 2) :
    ∑ i : Fin n, f i * 2 ^ i.1 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hshift : ∑ i : Fin n, f i.succ * 2 ^ (i.1 + 1) =
        2 * ∑ i : Fin n, f i.succ * 2 ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hshift, pow_succ']
    have h0 := hf 0
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

private lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  have hdedup : l.dedup.length = l.length := by
    rw [← List.card_toFinset]; exact h
  have heq : l.dedup = l := l.dedup_sublist.eq_of_length hdedup
  exact List.dedup_eq_self.mp heq

lemma permMask_perm_spec {L : ℕ} {ep : List ℕ}
    (hlen : ep.length = L)
    (hbij : ∀ k < L, k ∈ ep) (m : ℕ) :
    permMask m ep < 2 ^ L ∧
    ∀ i : Fin L, bit (permMask m ep) (ep.getD i.1 0) = bit m i.1 := by
  have hnodup : ep.Nodup := by
    have hsub : List.range L ⊆ ep := fun x hx => hbij x (List.mem_range.mp hx)
    have hnd_r : (List.range L).Nodup := List.nodup_range
    have hcard_le : L ≤ ep.toFinset.card := by
      calc L = (List.range L).toFinset.card := by rw [List.toFinset_card_of_nodup hnd_r, List.length_range]
        _ ≤ ep.toFinset.card := Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    have hcard_eq : ep.toFinset.card = ep.length := by
      have hle := List.toFinset_card_le ep
      omega
    exact nodup_of_toFinset_card_eq hcard_eq
  have hlt : ∀ i : Fin ep.length, ep.getD i.1 0 < L := by
    intro i
    by_contra hge
    have hmem_range : ∀ x ∈ ep, x < L := by
      have hcard_r : (List.range L).toFinset.card = L := by
        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hcard_e : ep.toFinset.card = L := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
      have hsub : (List.range L).toFinset ⊆ ep.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hbij x (List.mem_range.mp (List.mem_toFinset.mp hx)))
      have heq : (List.range L).toFinset = ep.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      intro x hx
      have : x ∈ (List.range L).toFinset := heq ▸ List.mem_toFinset.mpr hx
      exact List.mem_range.mp (List.mem_toFinset.mp this)
    have : ep.getD i.1 0 = ep[i.1]'i.2 := by simp [List.getD_eq_getElem?_getD, i.2]
    exact hge (hmem_range _ (this ▸ List.getElem_mem i.2))
  let f : Fin L → Fin L := fun i => ⟨ep.getD i.1 0, hlt ⟨i.1, hlen ▸ i.2⟩⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : ep.getD a.1 0 = ep.getD b.1 0 := congrArg Fin.val hab
    have ha : a.1 < ep.length := hlen ▸ a.2
    have hb : b.1 < ep.length := hlen ▸ b.2
    have h1 : ep[a.1]'ha = ep[b.1]'hb := by
      simpa [List.getD_eq_getElem?_getD, ha, hb] using hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h1)
  let e : Fin L ≃ Fin L := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hsum : permMask m ep = ∑ j : Fin L, bit m (e.symm j).1 * 2 ^ j.1 := by
    rw [permMask_eq_sum]
    have hcast : ∑ i : Fin ep.length, bit m i.1 * 2 ^ ep.getD i.1 0 =
        ∑ i : Fin L, bit m i.1 * 2 ^ (e i).1 :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
    rw [hcast]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    simp
  constructor
  · rw [hsum]
    exact sum_bit_mul_pow_lt L _ (fun _ => bit_lt_two m _)
  · intro i
    rw [hsum]
    have hlt_e : (e i).1 < L := (e i).2
    have := sum_bit_mul_pow_eq_bit L (fun j => bit m (e.symm j).1) (fun _ => bit_lt_two m _) (e i).1
    rw [dite_eq_left hlt_e] at this
    simpa [e, f] using this

/-! ## Kronecker `c10Spec` Validity, `f2Row`, `M2`, and `kdotPartsFast_spec` -/

theorem c10Spec_valid : HypercubeC10Turan.KroneckerSDP.ValidSpec c10Spec :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The `k`-th coordinate (`k : Fin 7`) of global clean `Q₂ → Q₃` Gram row `g`. -/
def f2Row (g : ℕ) (k : Fin Q2_DIM) : ℤ :=
  HypercubeC10Turan.KroneckerSDP.unpackEntry c10Spec (f2CompactRows.getD g 0) Q2_DIM k

/-- Exact integer `Q₂ → Q₃` Gram matrix entry `M2 ga gb = ⟨f2Row ga, f2Row gb⟩`. -/
def M2 (ga gb : ℕ) : ℤ :=
  ∑ k : Fin Q2_DIM, f2Row ga k * f2Row gb k

lemma f2Row_zero (k : Fin Q2_DIM) : f2Row 0 k = 0 := by
  have h := cert_zeroCompactRow
  unfold checkZeroCompactRow at h
  rw [List.all_eq_true] at h
  have hk := h k (List.mem_finRange k)
  simpa [f2Row] using of_decide_eq_true hk

lemma M2_symm (ga gb : ℕ) : M2 ga gb = M2 gb ga := by
  unfold M2
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma M2_zero_left (gb : ℕ) : M2 0 gb = 0 := by
  simp [M2, f2Row_zero]

lemma M2_zero_right (ga : ℕ) : M2 ga 0 = 0 := by
  simp [M2, f2Row_zero]

lemma f2CompactRows_length : f2CompactRows.length = GLOBAL_ROW_COUNT := by
  have h := cert_extIdxConsistent
  unfold checkExtIdxConsistent at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h.1

private lemma checkF2CompactTblGo_sound :
    ∀ (g0 : ℕ) (rows : List ℕ),
      checkF2CompactTblGo g0 rows = true →
      ∀ (i : ℕ) (hi : i < rows.length),
        getF2Compact (g0 + i) = rows[i]'hi
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g0, v :: rest, hchk, 0, _ => by
    simp only [checkF2CompactTblGo] at hchk
    split at hchk
    · rename_i hok; simpa using Nat.beq_eq.mp hok
    · cases hchk
  | g0, v :: rest, hchk, i + 1, hi => by
    simp only [checkF2CompactTblGo, nat_add_eq] at hchk
    split at hchk
    · have ih := checkF2CompactTblGo_sound (g0 + 1) rest hchk i (Nat.lt_of_succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih
    · cases hchk

lemma getF2Compact_eq (g : ℕ) (hg : g < GLOBAL_ROW_COUNT) :
    getF2Compact g = f2CompactRows.getD g 0 := by
  have hlen : g < f2CompactRows.length := f2CompactRows_length ▸ hg
  have h := checkF2CompactTblGo_sound 0 f2CompactRows cert_f2CompactTbl g hlen
  simpa [List.getD_eq_getElem?_getD, hlen] using h

private lemma checkPackedVecSlice_sound :
    ∀ (rem g0 : ℕ),
      checkPackedVecSlice rem g0 = true →
      ∀ g, g0 ≤ g → g < g0 + rem →
        let pv := HypercubeC10Turan.KroneckerSDP.unpackRow c10Spec (getF2Compact g) Q2_DIM
        getPolyAsc polyAscTbl g = pv.polyAsc ∧
        getPolyDesc polyDescTbl g = pv.polyDesc ∧
        getSumBiased sumBiasedTbl g = pv.sumBiased
  | 0, _, _, _, h1, h2 => by omega
  | r + 1, g0, hchk, g, h1, h2 => by
    simp only [checkPackedVecSlice, nat_add_eq] at hchk
    split at hchk
    · rename_i hok
      by_cases hgg : g = g0
      · subst hgg
        simp only [Bool.and_eq_true, Nat.beq_eq] at hok
        exact ⟨hok.1.1, hok.1.2, hok.2⟩
      · exact checkPackedVecSlice_sound r (g0 + 1) hchk g (by omega) (by omega)
    · cases hchk

lemma packedVec_eq (g : ℕ) (hg : g < GLOBAL_ROW_COUNT) :
    let pv := HypercubeC10Turan.KroneckerSDP.unpackRow c10Spec (f2CompactRows.getD g 0) Q2_DIM
    getPolyAsc polyAscTbl g = pv.polyAsc ∧
    getPolyDesc polyDescTbl g = pv.polyDesc ∧
    getSumBiased sumBiasedTbl g = pv.sumBiased := by
  rw [← getF2Compact_eq g hg]
  by_cases h1 : g < 256
  · exact checkPackedVecSlice_sound 256 0 cert_packedVecTbl_low g (Nat.zero_le _) h1
  · by_cases h2 : g < 512
    · exact checkPackedVecSlice_sound 256 256 cert_packedVecTbl_mid g (by omega) (by omega)
    · exact checkPackedVecSlice_sound 254 512 cert_packedVecTbl_high g (by omega)
        (by unfold GLOBAL_ROW_COUNT at hg; omega)

/-- Exactness of the fast pure-GMP Kronecker inner product `kdotPartsFast`. -/
theorem kdotPartsFast_spec (ga gb : ℕ)
    (ha : ga < GLOBAL_ROW_COUNT) (hb : gb < GLOBAL_ROW_COUNT) :
    let parts := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl ga gb
    (parts.1 : ℤ) - (parts.2 : ℤ) = M2 ga gb := by
  unfold kdotPartsFast
  by_cases ha0 : ga = 0
  · subst ha0; simp [M2_zero_left]
  · by_cases hb0 : gb = 0
    · subst hb0; simp [ha0, M2_zero_right]
    · have hna : Nat.beq ga 0 = false := nat_beq_eq_false ha0
      have hnb : Nat.beq gb 0 = false := nat_beq_eq_false hb0
      simp only [hna, hnb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpa, _, hsa⟩ := packedVec_eq ga ha
      obtain ⟨_, hpd, hsb⟩ := packedVec_eq gb hb
      rw [hpa, hpd, hsa, hsb]
      exact HypercubeC10Turan.KroneckerSDP.kdotSignedParts_eq c10Spec_valid
        (f2CompactRows.getD ga 0) Q2_DIM (f2CompactRows.getD gb 0) Q2_DIM (le_refl _) (le_refl _)

/-! ## `M2 ≤ u2(a) + u2(b)` and `M2 ≤ D2_INT` from `CertU2Check` -/

private lemma mkU2RowsGo_spec (compactRows : List ℕ) (u2Vals : List ℤ) (gOff idx rem : ℕ) :
    (mkU2RowsGo compactRows u2Vals gOff idx rem).length = rem ∧
    ∀ m (hm : m < rem),
      (mkU2RowsGo compactRows u2Vals gOff idx rem)[m]'(by
        have hlen : (mkU2RowsGo compactRows u2Vals gOff idx rem).length = rem := by
          clear hm m
          induction rem generalizing idx with
          | zero => rfl
          | succ r ih => simp [mkU2RowsGo, ih]
        omega) =
        ⟨idx + m, gOff + (idx + m), u2Vals.getD (idx + m) 0,
          HypercubeC10Turan.KroneckerSDP.unpackRow c10Spec (compactRows.getD (gOff + (idx + m)) 0) Q2_DIM⟩ := by
  induction rem generalizing idx with
  | zero => exact ⟨rfl, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨hlen, hget⟩ := ih (idx + 1)
    refine ⟨by simp [mkU2RowsGo, hlen], fun m hm => ?_⟩
    cases m with
    | zero => simp [mkU2RowsGo]
    | succ m' =>
      have := hget m' (Nat.lt_of_succ_lt_succ hm)
      simpa [mkU2RowsGo, nat_add_eq, Nat.add_assoc, Nat.add_comm 1 m'] using this

private lemma u2Bound_of_checkUpperRange {gOff cnt : ℕ} {u2Vals : List ℤ}
    (hchk : HypercubeC10Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 cnt
      (mkU2RowsGo f2CompactRows u2Vals gOff 0 cnt) = true) :
    (∀ a b, a < cnt → b < cnt →
      M2 (gOff + a) (gOff + b) ≤ u2Vals.getD a 0 + u2Vals.getD b 0) ∧
    (∀ a, a < cnt → M2 (gOff + a) (gOff + a) ≤ (D2_INT : ℤ)) := by
  obtain ⟨hlen, hget⟩ := mkU2RowsGo_spec f2CompactRows u2Vals gOff 0 cnt
  have hidx : ∀ m (hm : m < (mkU2RowsGo f2CompactRows u2Vals gOff 0 cnt).length),
      U2CheckRow.idx ((mkU2RowsGo f2CompactRows u2Vals gOff 0 cnt)[m]'hm) = m := by
    intro m hm
    have hm' : m < cnt := hlen ▸ hm
    have hrow := hget m hm'
    simp [hrow]
  have hpair : ∀ {a b}, a ≤ b → b < cnt →
      M2 (gOff + a) (gOff + b) ≤ u2Vals.getD a 0 + u2Vals.getD b 0 ∧
      (a = b → M2 (gOff + a) (gOff + a) ≤ (D2_INT : ℤ)) := by
    intro a b hab hb
    have hb_len : b < (mkU2RowsGo f2CompactRows u2Vals gOff 0 cnt).length := by rw [hlen]; exact hb
    have hok := HypercubeC10Turan.KroneckerSDP.checkUpperRange_sound U2CheckRow.idx checkU2Pair
      0 cnt (mkU2RowsGo f2CompactRows u2Vals gOff 0 cnt) hidx hchk
      (Nat.zero_le a) (lt_of_le_of_lt hab hb) hab hb_len
    have hrowA := hget a (lt_of_le_of_lt hab hb)
    have hrowB := hget b hb
    simp only [hrowA, hrowB, Nat.zero_add, checkU2Pair, Bool.and_eq_true] at hok
    have hdot_eq : HypercubeC10Turan.KroneckerSDP.kdotSigned c10Spec
        (HypercubeC10Turan.KroneckerSDP.unpackRow c10Spec (f2CompactRows.getD (gOff + a) 0) Q2_DIM)
        (HypercubeC10Turan.KroneckerSDP.unpackRow c10Spec (f2CompactRows.getD (gOff + b) 0) Q2_DIM) =
        M2 (gOff + a) (gOff + b) :=
      HypercubeC10Turan.KroneckerSDP.kdotSigned_eq c10Spec_valid
        (f2CompactRows.getD (gOff + a) 0) Q2_DIM
        (f2CompactRows.getD (gOff + b) 0) Q2_DIM (le_refl _) (le_refl _)
    rw [hdot_eq] at hok
    refine ⟨of_decide_eq_true hok.1, fun heq => ?_⟩
    subst heq
    have hd := hok.2
    rw [nat_beq_self a] at hd
    simp only [↓reduceIte, Int.ofNat_eq_natCast] at hd
    exact of_decide_eq_true hd
  refine ⟨fun a b ha hb => ?_, fun a ha => (hpair (le_refl a) ha).2 rfl⟩
  rcases le_total a b with hab | hba
  · exact (hpair hab hb).1
  · rw [M2_symm, add_comm (u2Vals.getD a 0)]
    exact (hpair hba ha).1

lemma M2_le_u2_empty {a b : ℕ} (ha : a < 231) (hb : b < 231) :
    M2 (1 + a) (1 + b) ≤ (u2Table.getD 0 []).getD a 0 + (u2Table.getD 0 []).getD b 0 :=
  (u2Bound_of_checkUpperRange cert_u2Bound_empty).1 a b ha hb

lemma M2_le_u2_singleEdge {a b : ℕ} (ha : a < 180) (hb : b < 180) :
    M2 (232 + a) (232 + b) ≤ (u2Table.getD 1 []).getD a 0 + (u2Table.getD 1 []).getD b 0 :=
  (u2Bound_of_checkUpperRange cert_u2Bound_singleEdge).1 a b ha hb

lemma M2_le_u2_parallelPair {a b : ℕ} (ha : a < 148) (hb : b < 148) :
    M2 (412 + a) (412 + b) ≤ (u2Table.getD 2 []).getD a 0 + (u2Table.getD 2 []).getD b 0 :=
  (u2Bound_of_checkUpperRange cert_u2Bound_parallelPair).1 a b ha hb

lemma M2_le_u2_adjacentPair {a b : ℕ} (ha : a < 112) (hb : b < 112) :
    M2 (560 + a) (560 + b) ≤ (u2Table.getD 3 []).getD a 0 + (u2Table.getD 3 []).getD b 0 :=
  (u2Bound_of_checkUpperRange cert_u2Bound_adjacentPair).1 a b ha hb

lemma M2_le_u2_threeEdgePath {a b : ℕ} (ha : a < 60) (hb : b < 60) :
    M2 (672 + a) (672 + b) ≤ (u2Table.getD 4 []).getD a 0 + (u2Table.getD 4 []).getD b 0 :=
  (u2Bound_of_checkUpperRange cert_u2Bound_threeEdgePath).1 a b ha hb

lemma M2_le_u2_fourCycle {a b : ℕ} (ha : a < 34) (hb : b < 34) :
    M2 (732 + a) (732 + b) ≤ (u2Table.getD 5 []).getD a 0 + (u2Table.getD 5 []).getD b 0 :=
  (u2Bound_of_checkUpperRange cert_u2Bound_fourCycle).1 a b ha hb

theorem M2_diag_le_D2 (g : ℕ) (hg : g < GLOBAL_ROW_COUNT) :
    M2 g g ≤ (D2_INT : ℤ) := by
  by_cases hZero : g = 0
  · subst hZero; rw [M2_zero_left]; exact Nat.cast_nonneg D2_INT
  · by_cases hEmpty : g < 232
    · have := (u2Bound_of_checkUpperRange cert_u2Bound_empty).2 (g - 1) (by omega)
      have heq : 1 + (g - 1) = g := by omega
      rwa [heq] at this
    · by_cases hSingle : g < 412
      · have := (u2Bound_of_checkUpperRange cert_u2Bound_singleEdge).2 (g - 232) (by omega)
        have heq : 232 + (g - 232) = g := by omega
        rwa [heq] at this
      · by_cases hPar : g < 560
        · have := (u2Bound_of_checkUpperRange cert_u2Bound_parallelPair).2 (g - 412) (by omega)
          have heq : 412 + (g - 412) = g := by omega
          rwa [heq] at this
        · by_cases hAdj : g < 672
          · have := (u2Bound_of_checkUpperRange cert_u2Bound_adjacentPair).2 (g - 560) (by omega)
            have heq : 560 + (g - 560) = g := by omega
            rwa [heq] at this
          · by_cases hPath : g < 732
            · have := (u2Bound_of_checkUpperRange cert_u2Bound_threeEdgePath).2 (g - 672) (by omega)
              have heq : 672 + (g - 672) = g := by omega
              rwa [heq] at this
            · have := (u2Bound_of_checkUpperRange cert_u2Bound_fourCycle).2 (g - 732)
                (by unfold GLOBAL_ROW_COUNT at hg; omega)
              have heq : 732 + (g - 732) = g := by omega
              rwa [heq] at this

theorem M2_le_D2 (ga gb : ℕ) (ha : ga < GLOBAL_ROW_COUNT) (hb : gb < GLOBAL_ROW_COUNT) :
    M2 ga gb ≤ (D2_INT : ℤ) := by
  have hsq : (0 : ℤ) ≤ ∑ k : Fin Q2_DIM, (f2Row ga k - f2Row gb k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ k : Fin Q2_DIM, (f2Row ga k - f2Row gb k) ^ 2 =
      M2 ga ga + M2 gb gb - 2 * M2 ga gb := by
    unfold M2
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hda := M2_diag_le_D2 ga ha
  have hdb := M2_diag_le_D2 gb hb
  linarith

/-! ## Consistency of `f2GlobalIdx` and `f2LocalIdx` & `M2_le_u2_same_m2` -/

private lemma checkExtIdxConsistentGo_sound (gOff cnt : ℕ) :
    ∀ (gs ls : List ℕ),
      checkExtIdxConsistentGo gOff cnt gs ls = true →
      gs.length = ls.length ∧
      ∀ em, em < ls.length →
        let g := gs.getD em 0
        let l := ls.getD em 255
        if l < cnt then g = gOff + l else l = 255 ∧ g = 0
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | g :: gs, l :: ls, hchk => by
    unfold checkExtIdxConsistentGo at hchk
    dsimp only at hchk
    set ok := if Nat.blt l cnt = true then Nat.beq g (Nat.add gOff l) else Nat.beq l 255 && Nat.beq g 0
    have hstep : ok = true ∧ checkExtIdxConsistentGo gOff cnt gs ls = true := by
      cases hok : ok
      · rw [hok] at hchk; simp at hchk
      · rw [hok] at hchk; exact ⟨rfl, by simpa using hchk⟩
    obtain ⟨hok, hrest_chk⟩ := hstep
    obtain ⟨hlen, hrest⟩ := checkExtIdxConsistentGo_sound gOff cnt gs ls hrest_chk
    refine ⟨by simp [hlen], fun em hem => ?_⟩
    cases em with
    | zero =>
      simp only [List.getD_cons_zero]
      by_cases hl : l < cnt
      · have hlt : Nat.blt l cnt = true := Nat.blt_eq.mpr hl
        simp only [ok, hlt, ↓reduceIte, Nat.beq_eq, nat_add_eq, hl] at hok ⊢
        exact hok
      · rw [ite_eq_right hl]
        have hlt : Nat.blt l cnt = false := nat_blt_eq_false hl
        simp only [ok, hlt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hok
        exact hok
    | succ em' =>
      simpa using hrest em' (Nat.lt_of_succ_lt_succ hem)
  | [], _ :: _, hchk => by simp [checkExtIdxConsistentGo] at hchk
  | _ :: _, [], hchk => by simp [checkExtIdxConsistentGo] at hchk

lemma extIdx_consistent (t : ℕ) (ht : t < 6) (em : ℕ) (hem : em < 256) :
    let gOff := q2TypeGOffs.getD t 0
    let cnt := q2TypeSizes.getD t 0
    let g := (extToGidxTables.getD t []).getD em 0
    let l := (extToLocalTables.getD t []).getD em 255
    if l < cnt then g = gOff + l else l = 255 ∧ g = 0 := by
  have h := cert_extIdxConsistent
  unfold checkExtIdxConsistent at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have ht_ok := h.2 t (List.mem_range.mpr ht)
  simp only [Nat.beq_eq] at ht_ok
  have hgo := (checkExtIdxConsistentGo_sound (q2TypeGOffs.getD t 0) (q2TypeSizes.getD t 0)
    (extToGidxTables.getD t []) (extToLocalTables.getD t []) ht_ok.2).2 em (ht_ok.1.2 ▸ hem)
  exact hgo

lemma q2ExtPerm_isPerm (g : ℕ) (hg : g < 8) :
    (q2ExtPerms.getD g []).length = 8 ∧ ∀ k < 8, k ∈ q2ExtPerms.getD g [] := by
  interval_cases g <;> decide

lemma extPerm_lt (g em : ℕ) (hg : g < 8) : extPerm g em < 256 := by
  have h := q2ExtPerm_isPerm g hg
  simpa [extPerm] using (permMask_perm_spec h.1 h.2 em).1

lemma q2IsoOf_lt (m2 : ℕ) : q2IsoOf m2 < 8 := by
  by_cases hm2 : m2 < 16
  · interval_cases m2 <;> decide
  · unfold q2IsoOf
    have hlen : q2IsoOfList.length = 16 := rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide

lemma extToGidx_lt (t em : ℕ) (ht : t < 6) (hem : em < 256) :
    (extToGidxTables.getD t []).getD em 0 < GLOBAL_ROW_COUNT := by
  have hc := extIdx_consistent t ht em hem
  dsimp only at hc
  unfold GLOBAL_ROW_COUNT
  have hvals : q2TypeGOffs.getD t 0 + q2TypeSizes.getD t 0 ≤ 766 := by
    interval_cases t <;> decide
  split_ifs at hc <;> omega

lemma f2GlobalIdx_lt (m2 em : ℕ) :
    f2GlobalIdx m2 em < GLOBAL_ROW_COUNT := by
  unfold f2GlobalIdx
  set t := q2TypeOf m2
  by_cases ht : 6 ≤ t
  · have hble : Nat.ble 6 t = true := Nat.ble_eq.mpr ht
    simp only [hble, ↓reduceIte]; unfold GLOBAL_ROW_COUNT; omega
  · have hble : Nat.ble 6 t = false := nat_ble_eq_false ht
    simp only [hble, Bool.false_eq_true, ↓reduceIte]
    exact extToGidx_lt t (extPerm (q2IsoOf m2) em) (by omega) (extPerm_lt _ em (q2IsoOf_lt m2))

lemma f2LocalIdx_lt_256 (m2 em : ℕ) :
    f2LocalIdx m2 em < 256 := by
  unfold f2LocalIdx
  set t := q2TypeOf m2
  by_cases ht : 6 ≤ t
  · have hble : Nat.ble 6 t = true := Nat.ble_eq.mpr ht
    simp only [hble, ↓reduceIte]; omega
  · have hble : Nat.ble 6 t = false := nat_ble_eq_false ht
    simp only [hble, Bool.false_eq_true, ↓reduceIte]
    have hc := extIdx_consistent t (by omega) (extPerm (q2IsoOf m2) em)
      (extPerm_lt _ em (q2IsoOf_lt m2))
    dsimp only at hc
    have hsz : q2TypeSizes.getD t 0 ≤ 231 := by interval_cases t <;> decide
    split_ifs at hc <;> omega

/-- If two clean `Q₂ → Q₃` extensions share the same 4-bit `Q₂` mask `m2` (with `q2TypeOf m2 < 6`
and clean local indices), then `M2 ≤ u2(a) + u2(b)`. -/
theorem M2_le_u2_same_m2 {m2 emA emB : ℕ}
    (ht : q2TypeOf m2 < 6)
    (hA : f2LocalIdx m2 emA < q2TypeSizes.getD (q2TypeOf m2) 0)
    (hB : f2LocalIdx m2 emB < q2TypeSizes.getD (q2TypeOf m2) 0) :
    M2 (f2GlobalIdx m2 emA) (f2GlobalIdx m2 emB) ≤
      (u2Table.getD (q2TypeOf m2) []).getD (f2LocalIdx m2 emA) 0 +
      (u2Table.getD (q2TypeOf m2) []).getD (f2LocalIdx m2 emB) 0 := by
  have hg : q2IsoOf m2 < 8 := q2IsoOf_lt m2
  have hble : Nat.ble 6 (q2TypeOf m2) = false := nat_ble_eq_false (by omega)
  have hga : f2GlobalIdx m2 emA = (extToGidxTables.getD (q2TypeOf m2) []).getD (extPerm (q2IsoOf m2) emA) 0 := by
    simp [f2GlobalIdx, hble]
  have hgb : f2GlobalIdx m2 emB = (extToGidxTables.getD (q2TypeOf m2) []).getD (extPerm (q2IsoOf m2) emB) 0 := by
    simp [f2GlobalIdx, hble]
  have hla : f2LocalIdx m2 emA = (extToLocalTables.getD (q2TypeOf m2) []).getD (extPerm (q2IsoOf m2) emA) 255 := by
    simp [f2LocalIdx, hble]
  have hlb : f2LocalIdx m2 emB = (extToLocalTables.getD (q2TypeOf m2) []).getD (extPerm (q2IsoOf m2) emB) 255 := by
    simp [f2LocalIdx, hble]
  have hcA := extIdx_consistent (q2TypeOf m2) ht (extPerm (q2IsoOf m2) emA) (extPerm_lt _ emA hg)
  have hcB := extIdx_consistent (q2TypeOf m2) ht (extPerm (q2IsoOf m2) emB) (extPerm_lt _ emB hg)
  rw [hga, hgb]; rw [hla] at hA ⊢; rw [hlb] at hB ⊢
  dsimp only at hcA hcB
  rw [ite_eq_left hA] at hcA; rw [ite_eq_left hB] at hcB
  rw [hcA, hcB]
  generalize q2TypeOf m2 = t at ht hA hB ⊢
  interval_cases t
  · exact M2_le_u2_empty hA hB
  · exact M2_le_u2_singleEdge hA hB
  · exact M2_le_u2_parallelPair hA hB
  · exact M2_le_u2_adjacentPair hA hB
  · exact M2_le_u2_threeEdgePath hA hB
  · exact M2_le_u2_fourCycle hA hB

/-! ## `Aut(Q₂)` Invariance of `M2` -/

private lemma permMask_comp_of_extPerm {gA gB gC gD : ℕ}
    (hA : gA < 8) (hB : gB < 8) (hC : gC < 8) (hD : gD < 8)
    (heq : ∀ i < 8,
      (q2ExtPerms.getD gB []).getD ((q2ExtPerms.getD gA []).getD i 0) 0 =
      (q2ExtPerms.getD gD []).getD ((q2ExtPerms.getD gC []).getD i 0) 0)
    (em : ℕ) :
    extPerm gB (extPerm gA em) = extPerm gD (extPerm gC em) := by
  have hpA := q2ExtPerm_isPerm gA hA
  have hpB := q2ExtPerm_isPerm gB hB
  have hpC := q2ExtPerm_isPerm gC hC
  have hpD := q2ExtPerm_isPerm gD hD
  have hbitA := (permMask_perm_spec hpA.1 hpA.2 em).2
  have hbitB := (permMask_perm_spec hpB.1 hpB.2 (extPerm gA em)).2
  have hbitC := (permMask_perm_spec hpC.1 hpC.2 em).2
  have hbitD := (permMask_perm_spec hpD.1 hpD.2 (extPerm gC em)).2
  have hltL : extPerm gB (extPerm gA em) < 2 ^ 8 := (permMask_perm_spec hpB.1 hpB.2 _).1
  have hltR : extPerm gD (extPerm gC em) < 2 ^ 8 := (permMask_perm_spec hpD.1 hpD.2 _).1
  have heq_bits : ∀ k < 8, bit (extPerm gB (extPerm gA em)) k = bit (extPerm gD (extPerm gC em)) k := by
    intro k hk
    obtain ⟨jB, hjB_eq⟩ : ∃ jB : Fin 8, (q2ExtPerms.getD gB []).getD jB.1 0 = k := by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hpB.2 k hk)
      refine ⟨⟨j, hpB.1 ▸ hj⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hget
    obtain ⟨iA, hiA_eq⟩ : ∃ iA : Fin 8, (q2ExtPerms.getD gA []).getD iA.1 0 = jB.1 := by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hpA.2 jB.1 jB.2)
      refine ⟨⟨j, hpA.1 ▸ hj⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hget
    have hlhs : bit (extPerm gB (extPerm gA em)) k = bit em iA.1 := by
      rw [← hjB_eq, extPerm, hbitB jB, ← hiA_eq, extPerm, hbitA iA]
    have hcomp : (q2ExtPerms.getD gD []).getD ((q2ExtPerms.getD gC []).getD iA.1 0) 0 = k := by
      rw [← heq iA.1 iA.2, hiA_eq, hjB_eq]
    have hjC_lt : (q2ExtPerms.getD gC []).getD iA.1 0 < 8 := by
      have hall : ∀ x ∈ q2ExtPerms.getD gC [], x < 8 := by interval_cases gC <;> decide
      set lC := q2ExtPerms.getD gC []
      have hiA' : iA.1 < lC.length := by rw [hpC.1]; exact iA.2
      have hmem : lC.getD iA.1 0 ∈ lC := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA']
        exact List.getElem_mem hiA'
      exact hall _ hmem
    have hrhs : bit (extPerm gD (extPerm gC em)) k = bit em iA.1 := by
      rw [← hcomp, extPerm, hbitD ⟨(q2ExtPerms.getD gC []).getD iA.1 0, hjC_lt⟩, extPerm, hbitC iA]
    rw [hlhs, hrhs]
  have hrec : ∀ x < 2 ^ 8, x = ∑ k : Fin 8, bit x k.1 * 2 ^ k.1 := by
    intro x hx
    have hgo : ∀ n y, y < 2 ^ n → y = ∑ k : Fin n, bit y k.1 * 2 ^ k.1 := by
      intro n
      induction n with
      | zero => intro y hy; simp; omega
      | succ n ihn =>
        intro y hy
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        have hshift : ∑ k : Fin n, bit y (k.1 + 1) * 2 ^ (k.1 + 1) =
            2 * ∑ k : Fin n, bit (y / 2) k.1 * 2 ^ k.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [bit_eq, pow_succ', Nat.div_div_eq_div_mul]
          ring
        rw [hshift, ← ihn (y / 2) (by rw [pow_succ'] at hy; omega)]
        simp only [bit_eq, pow_zero, Nat.div_one]
        omega
    exact hgo 8 x hx
  rw [hrec _ hltL, hrec _ hltR]
  refine Finset.sum_congr rfl fun k _ => by rw [heq_bits k.1 k.2]

private lemma checkStabPreservesCleanGo_sound (cleanBits s : ℕ) :
    ∀ (em0 : ℕ) (gTbl : List ℕ),
      checkStabPreservesCleanGo cleanBits s em0 gTbl = true →
      ∀ (i : ℕ) (hi : i < gTbl.length),
        let em := em0 + i
        let g := gTbl[i]'hi
        let inClean := Nat.beq (bit cleanBits em) 1
        let inClean' := Nat.beq (bit cleanBits (extPerm s em)) 1
        inClean = inClean' ∧ (if inClean = true then 0 < g else g = 0)
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | em0, g :: rest, hchk, 0, _ => by
    unfold checkStabPreservesCleanGo at hchk
    dsimp only at hchk
    set inClean := Nat.beq (bit cleanBits em0) 1
    set inClean' := Nat.beq (bit cleanBits (extPerm s em0)) 1
    have hstep :
        ((inClean == inClean') && (if inClean = true then Nat.blt 0 g else Nat.beq g 0)) = true := by
      cases hok : ((inClean == inClean') && (if inClean = true then Nat.blt 0 g else Nat.beq g 0))
      · rw [hok] at hchk; simp at hchk
      · rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hstep
    dsimp only
    rw [Nat.add_zero]
    refine ⟨hstep.1, ?_⟩
    by_cases hc : Nat.beq (bit cleanBits em0) 1 = true
    · have h2 := hstep.2
      simp only [inClean, hc, ↓reduceIte] at h2 ⊢
      exact Nat.blt_eq.mp h2
    · have h2 := hstep.2
      simp only [inClean, hc] at h2 ⊢
      exact Nat.beq_eq.mp h2
  | em0, g :: rest, hchk, i + 1, hi => by
    unfold checkStabPreservesCleanGo at hchk
    dsimp only at hchk
    set inClean := Nat.beq (bit cleanBits em0) 1
    set inClean' := Nat.beq (bit cleanBits (extPerm s em0)) 1
    have hrest : checkStabPreservesCleanGo cleanBits s (em0 + 1) rest = true := by
      cases hok : ((inClean == inClean') && (if inClean = true then Nat.blt 0 g else Nat.beq g 0))
      · rw [hok] at hchk; simp at hchk
      · rw [hok] at hchk; simpa [nat_add_eq] using hchk
    have ih := checkStabPreservesCleanGo_sound cleanBits s (em0 + 1) rest hrest i (Nat.lt_of_succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

private lemma stabColCerts_bounds :
    ∀ c ∈ stabColCerts, c.1 < 6 ∧ c.2.1 < 8 := by
  decide

private lemma cleanExtsByType_lt_256 (t : ℕ) (ht : t < 6) :
    ∀ em ∈ cleanExtsByType.getD t [], em < 256 := by
  interval_cases t <;> decide

/-- Full `Aut(Q₂)` invariance of `M2` on all 4-bit `Q₂` masks and 8-bit `Q₂ → Q₃` extensions. -/
theorem M2_autQ2_inv {m2 emA emB h : ℕ} (hm2 : m2 < 16) (hh : h < 8) :
    M2 (f2GlobalIdx (q2Perm h m2) (extPerm h emA)) (f2GlobalIdx (q2Perm h m2) (extPerm h emB)) =
      M2 (f2GlobalIdx m2 emA) (f2GlobalIdx m2 emB) := by
  have hlaw := cert_q2AutStabLaw
  unfold checkQ2AutStabLaw at hlaw
  rw [List.all_eq_true] at hlaw
  have hm := hlaw m2 (List.mem_range.mpr hm2)
  rw [List.all_eq_true] at hm
  have hmh := hm h (List.mem_range.mpr hh)
  set t := q2TypeOf m2
  set m2' := q2Perm h m2
  set t' := q2TypeOf m2'
  have ht_eq : t' = t := by
    by_contra hne
    have hf : Nat.beq t' t = false := nat_beq_eq_false hne
    simp [t, m2', t', hf] at hmh
  have ht_eq_bool : (q2TypeOf m2').beq t = true := Nat.beq_eq.mpr ht_eq
  dsimp only at hmh
  rw [ht_eq_bool] at hmh
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hmh
  rcases hmh with ⟨⟨tc, s, cp, cs⟩, hmem_cert, hcert_match⟩
  have htc : tc = t := by
    by_contra hne
    have hf : Nat.beq tc t = false := nat_beq_eq_false hne
    simp [hf] at hcert_match
  subst htc
  rw [nat_beq_self t] at hcert_match
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hcert_match
  obtain ⟨ht_lt, hs_lt⟩ := stabColCerts_bounds (t, s, cp, cs) hmem_cert
  have hg1_lt : q2IsoOf m2 < 8 := q2IsoOf_lt m2
  have hg2_lt : q2IsoOf m2' < 8 := q2IsoOf_lt m2'
  have hcomp_eq : ∀ i < 8,
      (q2ExtPerms.getD (q2IsoOf m2') []).getD ((q2ExtPerms.getD h []).getD i 0) 0 =
      (q2ExtPerms.getD s []).getD ((q2ExtPerms.getD (q2IsoOf m2) []).getD i 0) 0 := fun i hi =>
    Nat.beq_eq.mp (hcert_match i (List.mem_range.mpr hi))
  have hA_eq := permMask_comp_of_extPerm hh hg2_lt hg1_lt hs_lt hcomp_eq emA
  have hB_eq := permMask_comp_of_extPerm hh hg2_lt hg1_lt hs_lt hcomp_eq emB
  have hble : Nat.ble 6 t = false := nat_ble_eq_false (by omega)
  simp only [f2GlobalIdx, show q2TypeOf m2' = t from ht_eq, show q2TypeOf m2 = t from rfl,
    hble, Bool.false_eq_true, ↓reduceIte, hA_eq, hB_eq]
  set a := extPerm (q2IsoOf m2) emA
  set b := extPerm (q2IsoOf m2) emB
  have ha_lt : a < 256 := extPerm_lt _ emA hg1_lt
  have hb_lt : b < 256 := extPerm_lt _ emB hg1_lt
  have hpres := cert_stabPreservesClean
  unfold checkStabPreservesClean at hpres
  rw [List.all_eq_true] at hpres
  have hpres_c := hpres (t, s, cp, cs) hmem_cert
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpres_c
  have hpres_go := checkStabPreservesCleanGo_sound (mkBitset (cleanExtsByType.getD t [])) s 0
    (extToGidxTables.getD t []) hpres_c.2
  have hclean_iff : ∀ x < 256,
      (x ∈ cleanExtsByType.getD t [] ↔ extPerm s x ∈ cleanExtsByType.getD t []) ∧
      (x ∉ cleanExtsByType.getD t [] → (extToGidxTables.getD t []).getD x 0 = 0) := by
    intro x hx
    have hx' : x < (extToGidxTables.getD t []).length := hpres_c.1 ▸ hx
    have hgo := hpres_go x hx'
    simp only [Nat.zero_add] at hgo
    rw [bit_mkBitset, bit_mkBitset] at hgo
    constructor
    · have h1 := hgo.1
      by_cases hmem : x ∈ cleanExtsByType.getD t [] <;>
        by_cases hmem' : extPerm s x ∈ cleanExtsByType.getD t [] <;>
        simp_all
    · intro hnot
      have h2 := hgo.2
      have hf0 : Nat.beq (if x ∈ cleanExtsByType.getD t [] then 1 else 0) 1 = false := by
        rw [ite_eq_right hnot]; rfl
      rw [hf0] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx']
      exact h2
  by_cases ha_clean : a ∈ cleanExtsByType.getD t []
  · by_cases hb_clean : b ∈ cleanExtsByType.getD t []
    · have hinv := cert_f2StabInvariance
      rw [List.all_eq_true] at hinv
      have hsc := hinv (t, s, cp, cs) hmem_cert
      unfold checkStabColCertPureNat at hsc
      dsimp only at hsc
      set permOk := (List.range Q2_DIM).all fun k => cp.contains k
      set signOk := (cs.length == Q2_DIM) && cs.all fun s => decide (s = 1 ∨ s = -1)
      have hps_true : (permOk && signOk && (cp.length == Q2_DIM)) = true := by
        cases hps : (permOk && signOk && (cp.length == Q2_DIM))
        · rw [hps] at hsc; simp at hsc
        · rfl
      rw [hps_true] at hsc
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsc
      simp only [Bool.and_eq_true] at hps_true
      have hok_ps : permOk = true ∧ signOk = true ∧ (cp.length == Q2_DIM) = true :=
        ⟨hps_true.1.1, hps_true.1.2, hps_true.2⟩
      have hcp_len : cp.length = Q2_DIM := beq_iff_eq.mp hok_ps.2.2
      have hcp_surj : ∀ k < Q2_DIM, k ∈ cp := fun k hk => by
        have := List.all_eq_true.mp hok_ps.1 k (List.mem_range.mpr hk)
        simpa using this
      have hcp_lt : ∀ k : Fin Q2_DIM, cp.getD k.1 0 < Q2_DIM := by
        intro k
        have hnd : cp.Nodup := by
          have hcard_r : (List.range Q2_DIM).toFinset.card = Q2_DIM := by
            rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
          have hsub : (List.range Q2_DIM).toFinset ⊆ cp.toFinset := fun x hx =>
            List.mem_toFinset.mpr (hcp_surj x (List.mem_range.mp (List.mem_toFinset.mp hx)))
          have hle : Q2_DIM ≤ cp.toFinset.card := hcard_r ▸ Finset.card_le_card hsub
          have hle2 := List.toFinset_card_le cp
          exact nodup_of_toFinset_card_eq (by omega)
        have hsub : (List.range Q2_DIM).toFinset ⊆ cp.toFinset := fun x hx =>
          List.mem_toFinset.mpr (hcp_surj x (List.mem_range.mp (List.mem_toFinset.mp hx)))
        have heq : (List.range Q2_DIM).toFinset = cp.toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [List.toFinset_card_of_nodup hnd, hcp_len,
              List.toFinset_card_of_nodup List.nodup_range, List.length_range])
        have hk' : k.1 < cp.length := by omega
        have hmem : cp.getD k.1 0 ∈ cp.toFinset := by
          rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          exact List.getElem_mem hk'
        exact List.mem_range.mp (List.mem_toFinset.mp (heq ▸ hmem))
      let pFun : Fin Q2_DIM → Fin Q2_DIM := fun k => ⟨cp.getD k.1 0, hcp_lt k⟩
      have hp_surj : Function.Surjective pFun := by
        intro y
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hcp_surj y.1 y.2)
        refine ⟨⟨i, by omega⟩, Fin.ext ?_⟩
        simpa [pFun, List.getD_eq_getElem?_getD, hi] using hget
      let pEquiv : Fin Q2_DIM ≃ Fin Q2_DIM :=
        Equiv.ofBijective pFun (Finite.surjective_iff_bijective.mp hp_surj)
      have hcs_all : (cs.length == Q2_DIM) = true ∧ (cs.all fun s => decide (s = 1 ∨ s = -1)) = true := by
        simpa [signOk] using hok_ps.2.1
      have hcs_len : cs.length = Q2_DIM := beq_iff_eq.mp hcs_all.1
      have hcs_pm : ∀ k : Fin Q2_DIM, cs.getD k.1 0 = 1 ∨ cs.getD k.1 0 = -1 := by
        intro k
        have hk' : k.1 < cs.length := by omega
        have hmem : cs.getD k.1 0 ∈ cs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          exact List.getElem_mem hk'
        exact of_decide_eq_true (List.all_eq_true.mp hcs_all.2 _ hmem)
      have hcs_sq : ∀ k : Fin Q2_DIM, (cs.getD k.1 0) * (cs.getD k.1 0) = 1 := by
        intro k
        rcases hcs_pm k with h1 | hm1
        · rw [h1]; rfl
        · rw [hm1]; rfl
      have hrow_eq : ∀ em ∈ cleanExtsByType.getD t [], ∀ k : Fin Q2_DIM,
          f2Row ((extToGidxTables.getD t []).getD (extPerm s em) 0) k =
            cs.getD k.1 0 * f2Row ((extToGidxTables.getD t []).getD em 0) (pEquiv k) := by
        intro em hem k
        have hem_lt : em < 256 := cleanExtsByType_lt_256 t ht_lt em hem
        have hg1_bound : (extToGidxTables.getD t []).getD em 0 < GLOBAL_ROW_COUNT :=
          extToGidx_lt t em ht_lt hem_lt
        have hg2_bound : (extToGidxTables.getD t []).getD (extPerm s em) 0 < GLOBAL_ROW_COUNT :=
          extToGidx_lt t (extPerm s em) ht_lt (extPerm_lt s em hs_lt)
        have h1 := List.all_eq_true.mp hsc em hem
        have h2 := List.all_eq_true.mp h1 k.1 (List.mem_range.mpr k.2)
        have hpk_blt : Nat.blt (cp.getD k.1 0) Q2_DIM = true := Nat.blt_eq.mpr (hcp_lt k)
        rw [hpk_blt, ite_eq_left rfl] at h2
        rw [getF2Compact_eq _ hg1_bound, getF2Compact_eq _ hg2_bound] at h2
        have hk_cs : k.1 < cs.length := by omega
        have hmap_get : (cs.map fun x => decide (x = 1)).getD k.1 false = decide (cs.getD k.1 0 = 1) := by
          simp [List.getD_eq_getElem?_getD, hk_cs]
        rw [hmap_get] at h2
        have hf2_unpack : ∀ (g : ℕ) (j : Fin Q2_DIM),
            f2Row g j = ((rawBiasedCoord (f2CompactRows.getD g 0) j.1 : ℕ) : ℤ) - 544 := by
          intro g j
          unfold f2Row HypercubeC10Turan.KroneckerSDP.unpackEntry rawBiasedCoord
          have hj : j.1 < Q2_DIM := j.2
          simp only [hj, ↓reduceIte, c10Spec, Q2_BIAS, Int.ofNat_eq_natCast, nat_div_eq, nat_mod_eq, nat_pow_eq]
          rfl
        have hpEq_val : (pEquiv k).1 = cp.getD k.1 0 := rfl
        rw [hf2_unpack, hf2_unpack, hpEq_val]
        rcases hcs_pm k with hpos | hneg
        · rw [hpos] at h2 ⊢
          simp only [decide_true, ↓reduceIte, Nat.beq_eq] at h2
          rw [h2]; ring
        · rw [hneg] at h2 ⊢
          have hdec_f : decide ((-1 : ℤ) = 1) = false := rfl
          rw [hdec_f] at h2
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.beq_eq, nat_add_eq] at h2
          unfold Q2_CBASE at h2
          omega
      generalize hga : (extToGidxTables.getD t []).getD a 0 = ga
      generalize hgb : (extToGidxTables.getD t []).getD b 0 = gb
      generalize hga' : (extToGidxTables.getD t []).getD (extPerm s a) 0 = ga'
      generalize hgb' : (extToGidxTables.getD t []).getD (extPerm s b) 0 = gb'
      have hra : ∀ k : Fin Q2_DIM, f2Row ga' k = cs.getD k.1 0 * f2Row ga (pEquiv k) := by
        rw [← hga, ← hga']; exact hrow_eq a ha_clean
      have hrb : ∀ k : Fin Q2_DIM, f2Row gb' k = cs.getD k.1 0 * f2Row gb (pEquiv k) := by
        rw [← hgb, ← hgb']; exact hrow_eq b hb_clean
      unfold M2
      calc ∑ k : Fin Q2_DIM, f2Row ga' k * f2Row gb' k
          = ∑ k : Fin Q2_DIM, f2Row ga (pEquiv k) * f2Row gb (pEquiv k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hra k, hrb k]
            have hsq := hcs_sq k
            calc cs.getD k.1 0 * f2Row ga (pEquiv k) * (cs.getD k.1 0 * f2Row gb (pEquiv k))
                = (cs.getD k.1 0 * cs.getD k.1 0) * (f2Row ga (pEquiv k) * f2Row gb (pEquiv k)) := by ring
              _ = f2Row ga (pEquiv k) * f2Row gb (pEquiv k) := by rw [hsq, one_mul]
        _ = ∑ k : Fin Q2_DIM, f2Row ga k * f2Row gb k :=
            Equiv.sum_comp pEquiv (fun k : Fin Q2_DIM => f2Row ga k * f2Row gb k)
    · have hgb0 : (extToGidxTables.getD t []).getD b 0 = 0 := (hclean_iff b hb_lt).2 hb_clean
      have hb'_not : extPerm s b ∉ cleanExtsByType.getD t [] := fun h' =>
        hb_clean ((hclean_iff b hb_lt).1.mpr h')
      have hgb'0 : (extToGidxTables.getD t []).getD (extPerm s b) 0 = 0 :=
        (hclean_iff (extPerm s b) (extPerm_lt s b hs_lt)).2 hb'_not
      rw [hgb0, hgb'0, M2_zero_right, M2_zero_right]
  · have hga0 : (extToGidxTables.getD t []).getD a 0 = 0 := (hclean_iff a ha_lt).2 ha_clean
    have ha'_not : extPerm s a ∉ cleanExtsByType.getD t [] := fun h' =>
      ha_clean ((hclean_iff a ha_lt).1.mpr h')
    have hga'0 : (extToGidxTables.getD t []).getD (extPerm s a) 0 = 0 :=
      (hclean_iff (extPerm s a) (extPerm_lt s a hs_lt)).2 ha'_not
    rw [hga0, hga'0, M2_zero_left, M2_zero_left]

/-! ## `M1` (`Q₁ → Q₂` Gram Matrix) Properties -/

/-- Exact integer `Q₁ → Q₂` Gram matrix entry. -/
def M1 (b extA extB : ℕ) : ℤ :=
  m1Entry f1EmptyRows f1EdgeRows b extA extB

private lemma listDotInt_symm : ∀ xs ys : List ℤ, listDotInt xs ys = listDotInt ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [listDotInt, mul_comm x y, listDotInt_symm xs ys]

lemma M1_symm (b extA extB : ℕ) : M1 b extA extB = M1 b extB extA := by
  unfold M1 m1Entry
  by_cases ha : 8 ≤ extA <;> by_cases hb : 8 ≤ extB
  · simp only [Nat.ble_eq, ha, hb, ↓reduceIte]
  · simp only [Nat.ble_eq, ha, hb, ↓reduceIte]
  · simp only [Nat.ble_eq, ha, hb, ↓reduceIte]
  · simp only [Nat.ble_eq, ha, hb, ↓reduceIte]
    exact listDotInt_symm _ _

lemma M1_swapExt3 {b a c : ℕ} (hb : b < 2) (ha : a < 8) (hc : c < 8) :
    M1 b (swapExt3 a) (swapExt3 c) = M1 b a c := by
  have h := cert_f1InvAndDiag
  unfold checkF1InvAndDiag at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.2 b (List.mem_range.mpr hb) a (List.mem_range.mpr ha) c (List.mem_range.mpr hc)
  exact of_decide_eq_true h1

lemma M1_diag_le_D1 {b a : ℕ} (hb : b < 2) (ha : a < 8) :
    M1 b a a ≤ (D1_INT : ℤ) := by
  have h := cert_f1InvAndDiag
  unfold checkF1InvAndDiag at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.2 b (List.mem_range.mpr hb) a (List.mem_range.mpr ha)
  simpa [M1, Int.ofNat_eq_natCast] using of_decide_eq_true h1

/-- Coordinate `k : Fin 4` of the `Q₁ → Q₂` factor row `(b, ext)`. -/
def f1Row (b ext : ℕ) (k : Fin Q1_DIM) : ℤ :=
  if Nat.ble 8 ext then 0
  else
    let rows := if Nat.beq b 0 then f1EmptyRows else f1EdgeRows
    (rows.getD ext []).getD k.1 0

lemma M1_eq_sum_f1Row {b a c : ℕ} (hb : b < 2) (ha : a < 8) (hc : c < 8) :
    M1 b a c = ∑ k : Fin Q1_DIM, f1Row b a k * f1Row b c k := by
  interval_cases b <;> interval_cases a <;> interval_cases c <;> decide

theorem M1_le_D1 {b a c : ℕ} (hb : b < 2) (ha : a < 8) (hc : c < 8) :
    M1 b a c ≤ (D1_INT : ℤ) := by
  have hsq : (0 : ℤ) ≤ ∑ k : Fin Q1_DIM, (f1Row b a k - f1Row b c k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ k : Fin Q1_DIM, (f1Row b a k - f1Row b c k) ^ 2 =
      M1 b a a + M1 b c c - 2 * M1 b a c := by
    rw [M1_eq_sum_f1Row hb ha ha, M1_eq_sum_f1Row hb hc hc, M1_eq_sum_f1Row hb ha hc,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hda := M1_diag_le_D1 hb ha
  have hdc := M1_diag_le_D1 hb hc
  linarith

/-! ## `Q₃` Table Lookup Specifications -/

private lemma checkQ3IdxSortedGo_sound (tbl : ChunkTree) :
    ∀ (rem c0 m0 : ℕ) (ms : List ℕ),
      checkQ3IdxSortedGo tbl rem c0 m0 ms = true →
      c0 + ms.length = CLEAN_Q3_COUNT ∧
      ∀ m, m0 ≤ m → m < m0 + rem →
        let idx := getQ3Idx tbl m
        if isCleanQ3 m = true then
          c0 ≤ idx ∧ idx < CLEAN_Q3_COUNT ∧ ms.getD (idx - c0) 9999 = m
        else CLEAN_Q3_COUNT ≤ idx
  | 0, c0, _, [], hchk => by
    simp only [checkQ3IdxSortedGo, Nat.beq_eq] at hchk
    exact ⟨by simp [hchk], fun _ h1 h2 => by omega⟩
  | 0, _, _, _ :: _, hchk => by simp [checkQ3IdxSortedGo] at hchk
  | rem + 1, c0, m0, ms, hchk => by
    unfold checkQ3IdxSortedGo at hchk
    dsimp only at hchk
    by_cases hcl0 : isCleanQ3 m0 = true
    · rw [hcl0, ite_eq_left rfl] at hchk
      cases ms with
      | nil => simp at hchk
      | cons head tail =>
        dsimp only at hchk
        have hstep : (Nat.beq head m0 && Nat.beq (getQ3Idx tbl m0) c0) = true ∧
            checkQ3IdxSortedGo tbl rem (c0 + 1) (m0 + 1) tail = true := by
          cases hok : (Nat.beq head m0 && Nat.beq (getQ3Idx tbl m0) c0)
          · rw [hok] at hchk; simp at hchk
          · rw [hok] at hchk; exact ⟨rfl, by simpa [nat_add_eq] using hchk⟩
        have hok := hstep.1
        simp only [Bool.and_eq_true, Nat.beq_eq] at hok
        obtain ⟨hlen_tail, hih⟩ := checkQ3IdxSortedGo_sound tbl rem (c0 + 1) (m0 + 1) tail hstep.2
        refine ⟨by simp only [List.length_cons]; omega, fun m hm1 hm2 => ?_⟩
        by_cases hmm : m = m0
        · subst hmm
          simp only [hcl0, ↓reduceIte, hok.2, Nat.sub_self, List.getD_cons_zero]
          exact ⟨le_refl _, by omega, hok.1⟩
        · have hrec := hih m (by omega) (by omega)
          dsimp only at hrec ⊢
          by_cases hclm : isCleanQ3 m = true
          · simp only [hclm, ↓reduceIte] at hrec ⊢
            have hsub : getQ3Idx tbl m - c0 = (getQ3Idx tbl m - (c0 + 1)) + 1 := by omega
            refine ⟨by omega, hrec.2.1, ?_⟩
            rw [hsub, List.getD_cons_succ]
            exact hrec.2.2
          · have hclf : isCleanQ3 m = false := Bool.eq_false_iff.mpr hclm
            simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
            exact hrec
    · have hclf0 : isCleanQ3 m0 = false := Bool.eq_false_iff.mpr hcl0
      rw [hclf0] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hstep : Nat.ble CLEAN_Q3_COUNT (getQ3Idx tbl m0) = true ∧
          checkQ3IdxSortedGo tbl rem c0 (m0 + 1) ms = true := by
        cases hok : Nat.ble CLEAN_Q3_COUNT (getQ3Idx tbl m0)
        · rw [hok] at hchk; simp at hchk
        · rw [hok] at hchk; exact ⟨rfl, by simpa [nat_add_eq] using hchk⟩
      obtain ⟨hlen_ms, hih⟩ := checkQ3IdxSortedGo_sound tbl rem c0 (m0 + 1) ms hstep.2
      refine ⟨hlen_ms, fun m hm1 hm2 => ?_⟩
      by_cases hmm : m = m0
      · subst hmm
        simp only [hclf0, Bool.false_eq_true, ↓reduceIte]
        exact Nat.ble_eq.mp hstep.1
      · exact hih m (by omega) (by omega)

lemma cleanQ3Masks_length : cleanQ3Masks.length = CLEAN_Q3_COUNT := by
  have h := (checkQ3IdxSortedGo_sound q3IdxTbl 4096 0 0 cleanQ3Masks cert_q3IdxTbl).1
  omega

lemma q3Idx_spec {m : ℕ} (hm : m < 4096) :
    let idx := getQ3Idx q3IdxTbl m
    if isCleanQ3 m = true then idx < CLEAN_Q3_COUNT ∧ cleanQ3Masks.getD idx 9999 = m
    else CLEAN_Q3_COUNT ≤ idx := by
  have h := (checkQ3IdxSortedGo_sound q3IdxTbl 4096 0 0 cleanQ3Masks cert_q3IdxTbl).2 m
    (Nat.zero_le _) hm
  dsimp only at h ⊢
  by_cases hcl : isCleanQ3 m = true
  · simp only [hcl, ↓reduceIte, Nat.sub_zero] at h ⊢
    exact ⟨h.2.1, h.2.2⟩
  · have hclf : isCleanQ3 m = false := Bool.eq_false_iff.mpr hcl
    simp only [hclf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h

private lemma getM1Biased_spec {b a c : ℕ} (hb : b < 2) (ha : a < 8) (hc : c < 8) :
    (getM1Biased b a c : ℤ) = m1Entry f1EmptyRows f1EdgeRows b a c + (TABLE_BIAS : ℤ) := by
  have h := cert_m1BiasedPacked
  unfold checkM1BiasedPacked at h
  simp only [List.all_eq_true] at h
  have h1 := h b (List.mem_range.mpr hb) a (List.mem_range.mpr ha) c (List.mem_range.mpr hc)
  simpa [Int.ofNat_eq_natCast] using of_decide_eq_true h1

private lemma q3Q1Pairs_lens :
    ∀ p ∈ q3Q1Pairs, p.2.1.length = 3 ∧ p.2.2.length = 3 := by
  decide

private lemma q1BiasedSumNatGo_spec (m : ℕ) :
    ∀ (ps : List (ℕ × List ℕ × List ℕ)),
      (∀ p ∈ ps, p.2.1.length = 3 ∧ p.2.2.length = 3) →
      (q1BiasedSumNatGo m ps : ℤ) =
        q1ScoreQ3Go f1EmptyRows f1EdgeRows m ps + (ps.length : ℤ) * (TABLE_BIAS : ℤ)
  | [], _ => by simp [q1BiasedSumNatGo, q1ScoreQ3Go]
  | (eb, eA, eB) :: rest, hlen => by
    have hhead := hlen (eb, eA, eB) List.mem_cons_self
    have hA : extractMask m eA < 8 := by
      have := extractMask_lt m eA; rw [hhead.1] at this; exact this
    have hB : extractMask m eB < 8 := by
      have := extractMask_lt m eB; rw [hhead.2] at this; exact this
    simp only [q1BiasedSumNatGo, q1ScoreQ3Go, nat_add_eq, Nat.cast_add, List.length_cons,
      Nat.cast_succ]
    rw [getM1Biased_spec (bit_lt_two m eb) hA hB,
      q1BiasedSumNatGo_spec m rest (fun p hp => hlen p (List.mem_cons_of_mem _ hp))]
    ring

private lemma checkU2BiasedHorner_sound :
    ∀ (rem cur : ℕ) (xs : List ℤ),
      checkU2BiasedHorner rem cur xs = true →
      ∀ k < rem,
        (((cur / TABLE_BASE ^ k) % TABLE_BASE : ℕ) : ℤ) = xs.getD k 0 + (TABLE_BIAS : ℤ)
  | 0, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | rem + 1, cur, [], hchk, k, hk => by
    simp only [checkU2BiasedHorner] at hchk
    split at hchk
    · rename_i hok
      cases k with
      | zero =>
        simp only [pow_zero, Nat.div_one, List.getD_nil, zero_add]
        exact_mod_cast Nat.beq_eq.mp hok
      | succ k' =>
        have ih := checkU2BiasedHorner_sound rem (cur / TABLE_BASE) [] hchk k'
          (Nat.lt_of_succ_lt_succ hk)
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        simpa using ih
    · cases hchk
  | rem + 1, cur, v :: rest, hchk, k, hk => by
    simp only [checkU2BiasedHorner] at hchk
    split at hchk
    · rename_i hok
      cases k with
      | zero =>
        simp only [pow_zero, Nat.div_one, List.getD_cons_zero]
        simpa [Int.ofNat_eq_natCast, nat_mod_eq] using of_decide_eq_true hok
      | succ k' =>
        have ih := checkU2BiasedHorner_sound rem (cur / TABLE_BASE) rest hchk k'
          (Nat.lt_of_succ_lt_succ hk)
        rw [pow_succ', ← Nat.div_div_eq_div_mul, List.getD_cons_succ]
        exact ih
    · cases hchk

private lemma getU2Biased_spec {t loc : ℕ} (ht : t < 6) (hloc : loc < 256) :
    (getU2Biased t loc : ℤ) = (u2Table.getD t []).getD loc 0 + (TABLE_BIAS : ℤ) := by
  have h := cert_u2BiasedPacked
  unfold checkU2BiasedPacked at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have ht_ok := h.2 t (List.mem_range.mpr ht)
  exact checkU2BiasedHorner_sound 256 (u2BiasedPacked.getD t 0) (u2Table.getD t []) ht_ok loc hloc

private lemma q3U2BiasedSumNatGo_spec (m : ℕ) :
    ∀ (fs : List (List ℕ × List ℕ)),
      (∀ p ∈ fs, q2TypeOf (extractMask m p.1) < 6) →
      (q3U2BiasedSumNatGo m fs : ℤ) =
        q3U2SumGo u2Table m fs + (fs.length : ℤ) * (TABLE_BIAS : ℤ)
  | [], _ => by simp [q3U2BiasedSumNatGo, q3U2SumGo]
  | (eQ2, eExt) :: rest, htypes => by
    have ht0 : q2TypeOf (extractMask m eQ2) < 6 := htypes (eQ2, eExt) List.mem_cons_self
    have hloc0 : f2LocalIdx (extractMask m eQ2) (extractMask m eExt) < 256 :=
      f2LocalIdx_lt_256 _ _
    simp only [q3U2BiasedSumNatGo, q3U2SumGo, nat_add_eq, Nat.cast_add, List.length_cons,
      Nat.cast_succ]
    rw [getU2Biased_spec ht0 hloc0,
      q3U2BiasedSumNatGo_spec m rest (fun p hp => htypes p (List.mem_cons_of_mem _ hp))]
    ring

private lemma checkCleanQ3MaskTblGo_sound :
    ∀ (c0 : ℕ) (ms : List ℕ),
      checkCleanQ3MaskTblGo c0 ms = true →
      ∀ (i : ℕ) (hi : i < ms.length),
        getCleanQ3Mask (c0 + i) = ms[i]'hi
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c0, m :: rest, hchk, 0, _ => by
    simp only [checkCleanQ3MaskTblGo] at hchk
    split at hchk
    · rename_i hok; simpa using Nat.beq_eq.mp hok
    · cases hchk
  | c0, m :: rest, hchk, i + 1, hi => by
    simp only [checkCleanQ3MaskTblGo, nat_add_eq] at hchk
    split at hchk
    · have ih := checkCleanQ3MaskTblGo_sound (c0 + 1) rest hchk i (Nat.lt_of_succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih
    · cases hchk

lemma getCleanQ3Mask_eq {c : ℕ} (hc : c < CLEAN_Q3_COUNT) :
    getCleanQ3Mask c = cleanQ3Masks.getD c 9999 := by
  have hlen : c < cleanQ3Masks.length := cleanQ3Masks_length ▸ hc
  have h := checkCleanQ3MaskTblGo_sound 0 cleanQ3Masks cert_cleanQ3MaskTbl c hlen
  simpa [List.getD_eq_getElem?_getD, hlen] using h

private lemma checkQ3TablesSlice_sound :
    ∀ (rem c0 : ℕ),
      (∀ c, c0 ≤ c → c < c0 + rem → ∀ p ∈ q3FaceExtEdges, q2TypeOf (extractMask (getCleanQ3Mask c) p.1) < 6) →
      checkQ3TablesSlice rem c0 = true →
      ∀ c, c0 ≤ c → c < c0 + rem →
        let m := getCleanQ3Mask c
        (getQ3Base q3BaseTbl c : ℤ) = q3BaseInt f1EmptyRows f1EdgeRows m ∧
        (getQ3Ub q3UbTbl c : ℤ) = q3UbInt f1EmptyRows f1EdgeRows u2Table m ∧
        getQ3Faces q3FacesTbl c = q3FacesPacked m
  | 0, _, _, _, _, h1, h2 => by omega
  | r + 1, c0, hfaces, hchk, c, h1, h2 => by
    simp only [checkQ3TablesSlice, nat_add_eq] at hchk
    split at hchk
    · rename_i hok
      by_cases hcc : c = c0
      · subst hcc
        set m := getCleanQ3Mask c
        simp only [Bool.and_eq_true, Nat.beq_eq, nat_mul_eq] at hok
        have hB := congrArg (fun x : ℕ => (x : ℤ)) hok.1.1
        have hU := congrArg (fun x : ℕ => (x : ℤ)) hok.1.2
        push_cast at hB hU
        rw [q1BiasedSumNatGo_spec m q3Q1Pairs q3Q1Pairs_lens] at hB
        have hlen12 : (q3Q1Pairs.length : ℤ) * (TABLE_BIAS : ℤ) = 201326592 := rfl
        rw [hlen12] at hB
        have hbase_eq : (getQ3Base q3BaseTbl c : ℤ) = q3BaseInt f1EmptyRows f1EdgeRows m := by
          unfold q3BaseInt
          simp only [Int.ofNat_eq_natCast, nat_mul_eq, Nat.cast_mul, q1ScoreQ3]
          linarith
        rw [q3U2BiasedSumNatGo_spec m q3FaceExtEdges (hfaces c (le_refl _) (by omega))] at hU
        have hlen6 : (q3FaceExtEdges.length : ℤ) * (TABLE_BIAS : ℤ) = 100663296 := rfl
        rw [hlen6] at hU
        have hub_eq : (getQ3Ub q3UbTbl c : ℤ) = q3UbInt f1EmptyRows f1EdgeRows u2Table m := by
          unfold q3UbInt
          linarith
        exact ⟨hbase_eq, hub_eq, hok.2⟩
      · exact checkQ3TablesSlice_sound r (c0 + 1)
          (fun x hx1 hx2 => hfaces x (by omega) (by omega)) hchk c (by omega) (by omega)
    · cases hchk

lemma q3Tables_spec {c : ℕ} (hc : c < CLEAN_Q3_COUNT) :
    let m := cleanQ3Masks.getD c 9999
    (getQ3Base q3BaseTbl c : ℤ) = q3BaseInt f1EmptyRows f1EdgeRows m ∧
    (getQ3Ub q3UbTbl c : ℤ) = q3UbInt f1EmptyRows f1EdgeRows u2Table m ∧
    getQ3Faces q3FacesTbl c = q3FacesPacked m := by
  have hfaces : ∀ idx < CLEAN_Q3_COUNT, ∀ p ∈ q3FaceExtEdges,
      q2TypeOf (extractMask (getCleanQ3Mask idx) p.1) < 6 := by
    intro idx hidx p hp
    rw [getCleanQ3Mask_eq hidx]
    have hlen : idx < cleanQ3Masks.length := cleanQ3Masks_length ▸ hidx
    have hmem : cleanQ3Masks.getD idx 9999 ∈ cleanQ3Masks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      exact List.getElem_mem hlen
    have hcv := cert_cleanQ3FacesValid
    unfold checkCleanQ3FacesValid at hcv
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcv _ hmem) p hp
    simp only [Bool.and_eq_true, Nat.blt_eq] at h1
    exact h1.1
  rw [← getCleanQ3Mask_eq hc]
  by_cases h1 : c < 500
  · exact checkQ3TablesSlice_sound 500 0 (fun x _ hx => hfaces x (by unfold CLEAN_Q3_COUNT; omega))
      cert_q3Tables_low c (Nat.zero_le _) h1
  · by_cases h2 : c < 1000
    · exact checkQ3TablesSlice_sound 500 500 (fun x _ hx => hfaces x (by unfold CLEAN_Q3_COUNT; omega))
        cert_q3Tables_lowMid c (by omega) h2
    · by_cases h3 : c < 1500
      · exact checkQ3TablesSlice_sound 500 1000 (fun x _ hx => hfaces x (by unfold CLEAN_Q3_COUNT; omega))
          cert_q3Tables_highMid c (by omega) h3
      · exact checkQ3TablesSlice_sound 469 1500 (fun x _ hx => hfaces x (by unfold CLEAN_Q3_COUNT; omega))
          cert_q3Tables_high c (by omega) (by unfold CLEAN_Q3_COUNT at hc; omega)

lemma q3Tables_spec_of_clean {m : ℕ} (hm : m < 4096) (hcl : isCleanQ3 m = true) :
    let c := getQ3Idx q3IdxTbl m
    c < CLEAN_Q3_COUNT ∧
    (getQ3Base q3BaseTbl c : ℤ) = q3BaseInt f1EmptyRows f1EdgeRows m ∧
    (getQ3Ub q3UbTbl c : ℤ) = q3UbInt f1EmptyRows f1EdgeRows u2Table m ∧
    getQ3Faces q3FacesTbl c = q3FacesPacked m := by
  have hi := q3Idx_spec hm
  simp only [hcl, ↓reduceIte] at hi
  have ht := q3Tables_spec hi.1
  rw [hi.2] at ht
  exact ⟨hi.1, ht⟩

/-! ## Extracting the 6 Face Global Indices from Base-`1024` `q3FacesPacked` -/

/-- Global `F₂` row index for local face `lf : Fin 6` of a 12-bit `Q₃` mask `m`. -/
def faceGidx (m : ℕ) (lf : Fin 6) : ℕ :=
  let pair := q3FaceExtEdges.getD lf.1 ([], [])
  f2GlobalIdx (extractMask m pair.1) (extractMask m pair.2)

lemma faceGidx_lt (m : ℕ) (lf : Fin 6) : faceGidx m lf < GLOBAL_ROW_COUNT :=
  f2GlobalIdx_lt _ _

private lemma q3FacesPackedGo_mul (m mult : ℕ) (faces : List (List ℕ × List ℕ)) :
    q3FacesPackedGo m mult faces = mult * q3FacesPackedGo m 1 faces := by
  induction faces generalizing mult with
  | nil => simp [q3FacesPackedGo]
  | cons f rest ih =>
    rcases f with ⟨eQ2, eExt⟩
    simp only [q3FacesPackedGo, nat_add_eq, nat_mul_eq]
    rw [ih (mult * 1024), ih 1024]; ring

lemma q3FacesPacked_extract (m : ℕ) (lf : Fin 6) :
    (q3FacesPacked m / 1024 ^ lf.1) % 1024 = faceGidx m lf := by
  have hlt : ∀ j : Fin 6, faceGidx m j < 1024 := fun j => by
    have := faceGidx_lt m j; unfold GLOBAL_ROW_COUNT at this; omega
  have hgo : ∀ (k : ℕ) (fs : List (List ℕ × List ℕ)),
      (∀ i (hi : i < fs.length), f2GlobalIdx (extractMask m (fs[i]'hi).1) (extractMask m (fs[i]'hi).2) < 1024) →
      k < fs.length →
      (q3FacesPackedGo m 1 fs / 1024 ^ k) % 1024 =
        f2GlobalIdx (extractMask m (fs.getD k ([], [])).1) (extractMask m (fs.getD k ([], [])).2) := by
    intro k fs
    induction fs generalizing k with
    | nil => intro _ hk; cases hk
    | cons f rest ih =>
      rcases f with ⟨eQ2, eExt⟩
      intro hall hk
      have h0 : f2GlobalIdx (extractMask m eQ2) (extractMask m eExt) < 1024 := hall 0 (Nat.zero_lt_succ _)
      simp only [q3FacesPackedGo, nat_add_eq, nat_mul_eq, mul_one]
      rw [q3FacesPackedGo_mul m 1024 rest]
      cases k with
      | zero =>
        simp only [pow_zero, Nat.div_one, List.getD_cons_zero]
        omega
      | succ k' =>
        have hdiv : (f2GlobalIdx (extractMask m eQ2) (extractMask m eExt) +
              1024 * q3FacesPackedGo m 1 rest) / 1024 ^ (k' + 1) =
            q3FacesPackedGo m 1 rest / 1024 ^ k' := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have h1 : (f2GlobalIdx (extractMask m eQ2) (extractMask m eExt) +
              1024 * q3FacesPackedGo m 1 rest) / 1024 = q3FacesPackedGo m 1 rest := by omega
          rw [h1]
        rw [hdiv]
        exact ih k' (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)) (Nat.lt_of_succ_lt_succ hk)
  have hall : ∀ i (hi : i < q3FaceExtEdges.length),
      f2GlobalIdx (extractMask m (q3FaceExtEdges[i]'hi).1) (extractMask m (q3FaceExtEdges[i]'hi).2) < 1024 := by
    intro i hi
    have hlen : q3FaceExtEdges.length = 6 := rfl
    have h := hlt ⟨i, hlen ▸ hi⟩
    simpa [faceGidx, List.getD_eq_getElem?_getD, hi] using h
  exact hgo lf.1 q3FaceExtEdges hall lf.2

/-! ## `psiQ4`, `q4_ub_bound`, and Complete Soundness of `checkAllP` -/

/-- Extract the 12-bit `Q₃` mask of facet `f : Fin 8` from a 32-bit `Q₄` mask `m4`. -/
def facetMask (m4 : ℕ) (f : Fin 8) : ℕ :=
  extractMask m4 (q4FacetEdges.getD f.1 [])

lemma facetMask_lt (m4 : ℕ) (f : Fin 8) : facetMask m4 f < 4096 := by
  have hlen : (q4FacetEdges.getD f.1 []).length = 12 := by fin_cases f <;> decide
  have := extractMask_lt m4 (q4FacetEdges.getD f.1 [])
  rw [hlen] at this; exact this

/-- The 24-pairing `Q₂ → Q₃` Gram score on a 32-bit `Q₄` mask `m4`. -/
def q4Q2Score (m4 : ℕ) : ℤ :=
  ∑ idx : Fin 24,
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    M2 (faceGidx (facetMask m4 ⟨p.1 % 8, Nat.mod_lt _ (by decide)⟩) ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩)
       (faceGidx (facetMask m4 ⟨p.2.2.1 % 8, Nat.mod_lt _ (by decide)⟩) ⟨p.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩)

/-- Exact integer `Q₄` objective `Ψ(m4) = ∑_{f : Fin 8} q3BaseInt(facet f) + 4 * q4Q2Score(m4)`. -/
def psiQ4 (m4 : ℕ) : ℤ :=
  (∑ f : Fin 8, q3BaseInt f1EmptyRows f1EdgeRows (facetMask m4 f)) + 4 * q4Q2Score m4

private lemma pairings24_shared_q2_edges (idx : Fin 24) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let eA := (q3FaceExtEdges.getD (p.2.1 % 6) ([], [])).1.map fun k => (q4FacetEdges.getD (p.1 % 8) []).getD k 99
    let eB := (q3FaceExtEdges.getD (p.2.2.2 % 6) ([], [])).1.map fun k => (q4FacetEdges.getD (p.2.2.1 % 8) []).getD k 99
    eA = eB ∧ p.1 < 8 ∧ p.2.1 < 6 ∧ p.2.2.1 < 8 ∧ p.2.2.2 < 6 := by
  fin_cases idx <;> decide

private lemma extractMask_compose_facet (m4 : ℕ) (f : Fin 8) (es : List ℕ)
    (hes : ∀ k ∈ es, k < 12) :
    extractMask (facetMask m4 f) es =
      extractMask m4 (es.map fun k => (q4FacetEdges.getD f.1 []).getD k 99) := by
  have hlen : (q4FacetEdges.getD f.1 []).length = 12 := by fin_cases f <;> decide
  rw [extractMask_eq_sum, extractMask_eq_sum]
  refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
  dsimp only [finCongr, Equiv.coe_fn_mk]
  have hi : i.1 < es.length := i.2
  have hk_mem : es.getD i.1 0 ∈ es := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hk12 : es.getD i.1 0 < 12 := hes _ hk_mem
  have hmap_get : (es.map fun k => (q4FacetEdges.getD f.1 []).getD k 99).getD i.1 0 =
      (q4FacetEdges.getD f.1 []).getD (es.getD i.1 0) 99 := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hbit : bit (facetMask m4 f) (es.getD i.1 0) =
      bit m4 ((q4FacetEdges.getD f.1 []).getD (es.getD i.1 0) 99) := by
    unfold facetMask
    rw [bit_extractMask, ite_eq_left (by omega)]
    set l := q4FacetEdges.getD f.1 []
    set k := es.getD i.1 0
    have hklen : k < l.length := by omega
    have hget : l.getD k 0 = l.getD k 99 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen]
      rfl
    rw [hget]
  simp only [Fin.val_cast]
  rw [hmap_get, hbit]

private lemma fin8_xMin (h : 0 < 8) : (⟨0, h⟩ : Fin 8) = 0 := rfl
private lemma fin8_xMax (h : 1 < 8) : (⟨1, h⟩ : Fin 8) = 1 := rfl
private lemma fin8_yMin (h : 2 < 8) : (⟨2, h⟩ : Fin 8) = 2 := rfl
private lemma fin8_yMax (h : 3 < 8) : (⟨3, h⟩ : Fin 8) = 3 := rfl
private lemma fin8_zMin (h : 4 < 8) : (⟨4, h⟩ : Fin 8) = 4 := rfl
private lemma fin8_zMax (h : 5 < 8) : (⟨5, h⟩ : Fin 8) = 5 := rfl
private lemma fin8_wMin (h : 6 < 8) : (⟨6, h⟩ : Fin 8) = 6 := rfl
private lemma fin8_wMax (h : 7 < 8) : (⟨7, h⟩ : Fin 8) = 7 := rfl

private lemma fin6_xLo (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
private lemma fin6_xHi (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
private lemma fin6_yLo (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
private lemma fin6_yHi (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
private lemma fin6_zLo (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
private lemma fin6_zHi (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

private lemma sum_fin24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) :
    ∑ idx : Fin 24, f idx =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
      f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ +
      f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

private lemma pairings24_sum_partition (val : Fin 8 → Fin 6 → ℤ) :
    ∑ idx : Fin 24,
      (val ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).1 % 8, Nat.mod_lt _ (by decide)⟩
           ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.1 % 6, Nat.mod_lt _ (by decide)⟩ +
       val ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
           ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.2.2 % 6, Nat.mod_lt _ (by decide)⟩) =
      ∑ f : Fin 8, ∑ lf : Fin 6, val f lf := by
  rw [sum_fin24]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_six, pairings24, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  norm_num only
  simp only [fin8_xMin, fin8_xMax, fin8_yMin, fin8_yMax, fin8_zMin, fin8_zMax, fin8_wMin, fin8_wMax,
    fin6_xLo, fin6_xHi, fin6_yLo, fin6_yHi, fin6_zLo, fin6_zHi]
  ring

private lemma q3FaceExtEdges_fst_lt (lf : Fin 6) :
    ∀ k ∈ (q3FaceExtEdges.getD lf.1 ([], [])).1, k < 12 := by
  fin_cases lf <;> decide

private lemma q3U2SumGo_eq_sum (m : ℕ) :
    q3U2SumGo u2Table m q3FaceExtEdges =
      ∑ lf : Fin 6,
        let pair := q3FaceExtEdges.getD lf.1 ([], [])
        let m2 := extractMask m pair.1
        (u2Table.getD (q2TypeOf m2) []).getD (f2LocalIdx m2 (extractMask m pair.2)) 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, q3FaceExtEdges, q3U2SumGo]
  rfl

/-- Additive 8-facet upper bound: for every clean `Q₄` mask `m4` (all 8 facets clean),
`psiQ4 m4 ≤ ∑ f : Fin 8, q3UbInt (facetMask m4 f)`. -/
theorem q4_ub_bound {m4 : ℕ} (hclean : ∀ f : Fin 8, isCleanQ3 (facetMask m4 f) = true) :
    psiQ4 m4 ≤ ∑ f : Fin 8, q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask m4 f) := by
  have hfaces_valid : ∀ (f : Fin 8) (lf : Fin 6),
      let pair := q3FaceExtEdges.getD lf.1 ([], [])
      let m2 := extractMask (facetMask m4 f) pair.1
      let em := extractMask (facetMask m4 f) pair.2
      q2TypeOf m2 < 6 ∧ f2LocalIdx m2 em < q2TypeSizes.getD (q2TypeOf m2) 0 := by
    intro f lf
    have hidx := q3Idx_spec (facetMask_lt m4 f)
    simp only [hclean f, ↓reduceIte] at hidx
    have hmem : facetMask m4 f ∈ cleanQ3Masks := by
      have hc : getQ3Idx q3IdxTbl (facetMask m4 f) < cleanQ3Masks.length :=
        cleanQ3Masks_length ▸ hidx.1
      rw [← hidx.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
      exact List.getElem_mem hc
    have hcv := cert_cleanQ3FacesValid
    unfold checkCleanQ3FacesValid at hcv
    have h1 := List.all_eq_true.mp hcv (facetMask m4 f) hmem
    have hlf_mem : q3FaceExtEdges.getD lf.1 ([], []) ∈ q3FaceExtEdges := by
      have hl : lf.1 < q3FaceExtEdges.length := lf.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      exact List.getElem_mem hl
    have h2 := List.all_eq_true.mp h1 _ hlf_mem
    simp only [Bool.and_eq_true, Nat.blt_eq] at h2
    exact h2
  let faceU2 : Fin 8 → Fin 6 → ℤ := fun f lf =>
    let pair := q3FaceExtEdges.getD lf.1 ([], [])
    let m2 := extractMask (facetMask m4 f) pair.1
    (u2Table.getD (q2TypeOf m2) []).getD (f2LocalIdx m2 (extractMask (facetMask m4 f) pair.2)) 0
  have hpair_le : ∀ idx : Fin 24,
      let p := pairings24.getD idx.1 (0, 0, 0, 0)
      let fa : Fin 8 := ⟨p.1 % 8, Nat.mod_lt _ (by decide)⟩
      let lfa : Fin 6 := ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩
      let fb : Fin 8 := ⟨p.2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
      let lfb : Fin 6 := ⟨p.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩
      M2 (faceGidx (facetMask m4 fa) lfa) (faceGidx (facetMask m4 fb) lfb) ≤
        faceU2 fa lfa + faceU2 fb lfb := by
    intro idx
    dsimp only
    set p := pairings24.getD idx.1 (0, 0, 0, 0)
    set fa : Fin 8 := ⟨p.1 % 8, Nat.mod_lt _ (by decide)⟩
    set lfa : Fin 6 := ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩
    set fb : Fin 8 := ⟨p.2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
    set lfb : Fin 6 := ⟨p.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩
    have hsh := pairings24_shared_q2_edges idx
    have hesA : ∀ k ∈ (q3FaceExtEdges.getD lfa.1 ([], [])).1, k < 12 := q3FaceExtEdges_fst_lt lfa
    have hesB : ∀ k ∈ (q3FaceExtEdges.getD lfb.1 ([], [])).1, k < 12 := q3FaceExtEdges_fst_lt lfb
    have hm2_eq : extractMask (facetMask m4 fa) (q3FaceExtEdges.getD lfa.1 ([], [])).1 =
        extractMask (facetMask m4 fb) (q3FaceExtEdges.getD lfb.1 ([], [])).1 := by
      rw [extractMask_compose_facet m4 fa _ hesA, extractMask_compose_facet m4 fb _ hesB, hsh.1]
    have hvA := hfaces_valid fa lfa
    have hvB := hfaces_valid fb lfb
    dsimp only at hvA hvB
    rw [← hm2_eq] at hvB
    have hle := M2_le_u2_same_m2 hvA.1 hvA.2 hvB.2
    simpa only [faceGidx, faceU2, hm2_eq] using hle
  have hsum_q2 : q4Q2Score m4 ≤ ∑ f : Fin 8, q3U2SumGo u2Table (facetMask m4 f) q3FaceExtEdges := by
    calc q4Q2Score m4
        ≤ ∑ idx : Fin 24,
            (faceU2 ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).1 % 8, Nat.mod_lt _ (by decide)⟩
                    ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.1 % 6, Nat.mod_lt _ (by decide)⟩ +
             faceU2 ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
                    ⟨(pairings24.getD idx.1 (0, 0, 0, 0)).2.2.2 % 6, Nat.mod_lt _ (by decide)⟩) :=
          Finset.sum_le_sum fun idx _ => hpair_le idx
      _ = ∑ f : Fin 8, ∑ lf : Fin 6, faceU2 f lf := pairings24_sum_partition faceU2
      _ = ∑ f : Fin 8, q3U2SumGo u2Table (facetMask m4 f) q3FaceExtEdges :=
          Finset.sum_congr rfl fun _ _ => (q3U2SumGo_eq_sum _).symm
  unfold psiQ4 q3UbInt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Exact soundness of `checkTightLeaf`: if all 8 facets are clean and `checkTightLeaf` returns
`true`, then `psiQ4 m4 ≤ TARGET_NUM`. -/
theorem checkTightLeaf_sound {m4 : ℕ}
    (hclean : ∀ f : Fin 8, isCleanQ3 (facetMask m4 f) = true)
    (hchk : checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
      (getQ3Idx q3IdxTbl (facetMask m4 0))
      (getQ3Idx q3IdxTbl (facetMask m4 1))
      (getQ3Idx q3IdxTbl (facetMask m4 2))
      (getQ3Idx q3IdxTbl (facetMask m4 3))
      (getQ3Idx q3IdxTbl (facetMask m4 4))
      (getQ3Idx q3IdxTbl (facetMask m4 5))
      (getQ3Idx q3IdxTbl (facetMask m4 6))
      (getQ3Idx q3IdxTbl (facetMask m4 7)) = true) :
    psiQ4 m4 ≤ (TARGET_NUM : ℤ) := by
  have htab : ∀ f : Fin 8,
      (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) : ℤ) =
        q3BaseInt f1EmptyRows f1EdgeRows (facetMask m4 f) ∧
      getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) =
        q3FacesPacked (facetMask m4 f) := fun f => by
    have h := q3Tables_spec_of_clean (facetMask_lt m4 f) (hclean f)
    exact ⟨h.2.1, h.2.2.2⟩
  have hfac : ∀ (f : Fin 8) (lf : Fin 6),
      (getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) / 1024 ^ lf.1) % 1024 =
        faceGidx (facetMask m4 f) lf := fun f lf => by
    rw [(htab f).2]
    exact q3FacesPacked_extract (facetMask m4 f) lf
  unfold checkTightLeaf at hchk
  dsimp only at hchk
  simp only [nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, Nat.ble_eq] at hchk
  have hchkZ :
      ((getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 0)) : ℤ) +
       (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 1)) : ℤ) +
       (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 2)) : ℤ) +
       (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 3)) : ℤ) +
       (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 4)) : ℤ) +
       (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 5)) : ℤ) +
       (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 6)) : ℤ) +
       (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 7)) : ℤ)) +
      (4 : ℤ) * (∑ idx : Fin 24,
        let p := pairings24.getD idx.1 (0, 0, 0, 0)
        let fa : Fin 8 := ⟨p.1 % 8, Nat.mod_lt _ (by decide)⟩
        let lfa : Fin 6 := ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩
        let fb : Fin 8 := ⟨p.2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
        let lfb : Fin 6 := ⟨p.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩
        let parts := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl
          (faceGidx (facetMask m4 fa) lfa) (faceGidx (facetMask m4 fb) lfb)
        ((parts.1 : ℤ) - (parts.2 : ℤ))) ≤ (TARGET_NUM : ℤ) := by
    have hleZ := Int.ofNat_le.mpr hchk
    have hfXLo : ∀ f : Fin 8, getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) % 1024 =
        faceGidx (facetMask m4 f) 0 := fun f => by simpa [Fin.val_zero] using hfac f 0
    have hfXHi : ∀ f : Fin 8, getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) / 1024 % 1024 =
        faceGidx (facetMask m4 f) 1 := fun f => by simpa using hfac f 1
    have hfYLo : ∀ f : Fin 8, getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) / 1048576 % 1024 =
        faceGidx (facetMask m4 f) 2 := fun f => by simpa using hfac f 2
    have hfYHi : ∀ f : Fin 8, getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) / 1073741824 % 1024 =
        faceGidx (facetMask m4 f) 3 := fun f => by simpa using hfac f 3
    have hfZLo : ∀ f : Fin 8, getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) / 1099511627776 % 1024 =
        faceGidx (facetMask m4 f) 4 := fun f => by simpa using hfac f 4
    have hfZHi : ∀ f : Fin 8, getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) / 1125899906842624 % 1024 =
        faceGidx (facetMask m4 f) 5 := fun f => by simpa using hfac f 5
    rw [hfXLo 0, hfXLo 1, hfXLo 2, hfXLo 3, hfXLo 4, hfXLo 5, hfXLo 6, hfXLo 7,
      hfXHi 0, hfXHi 1, hfXHi 2, hfXHi 3, hfXHi 4, hfXHi 5, hfXHi 6, hfXHi 7,
      hfYLo 0, hfYLo 1, hfYLo 2, hfYLo 3, hfYLo 4, hfYLo 5, hfYLo 6, hfYLo 7,
      hfYHi 0, hfYHi 1, hfYHi 2, hfYHi 3, hfYHi 4, hfYHi 5, hfYHi 6, hfYHi 7,
      hfZLo 0, hfZLo 1, hfZLo 2, hfZLo 3, hfZLo 4, hfZLo 5, hfZLo 6, hfZLo 7,
      hfZHi 0, hfZHi 1, hfZHi 2, hfZHi 3, hfZHi 4, hfZHi 5, hfZHi 6, hfZHi 7] at hleZ
    rw [sum_fin24]
    simp only [pairings24, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    norm_num only
    simp only [fin8_xMin, fin8_xMax, fin8_yMin, fin8_yMax, fin8_zMin, fin8_zMax, fin8_wMin, fin8_wMax,
      fin6_xLo, fin6_xHi, fin6_yLo, fin6_yHi, fin6_zLo, fin6_zHi]
    push_cast at hleZ
    linarith
  have hbase_eq :
      (∑ f : Fin 8, q3BaseInt f1EmptyRows f1EdgeRows (facetMask m4 f)) =
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 0)) : ℤ) +
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 1)) : ℤ) +
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 2)) : ℤ) +
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 3)) : ℤ) +
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 4)) : ℤ) +
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 5)) : ℤ) +
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 6)) : ℤ) +
        (getQ3Base q3BaseTbl (getQ3Idx q3IdxTbl (facetMask m4 7)) : ℤ) := by
    simp only [Fin.sum_univ_eight, ← (htab _).1]
  have hq2_eq : q4Q2Score m4 =
      ∑ idx : Fin 24,
        let p := pairings24.getD idx.1 (0, 0, 0, 0)
        let fa : Fin 8 := ⟨p.1 % 8, Nat.mod_lt _ (by decide)⟩
        let lfa : Fin 6 := ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩
        let fb : Fin 8 := ⟨p.2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
        let lfb : Fin 6 := ⟨p.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩
        let parts := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl
          (faceGidx (facetMask m4 fa) lfa) (faceGidx (facetMask m4 fb) lfb)
        ((parts.1 : ℤ) - (parts.2 : ℤ)) := by
    unfold q4Q2Score
    refine Finset.sum_congr rfl fun idx _ => ?_
    exact (kdotPartsFast_spec _ _ (faceGidx_lt _ _) (faceGidx_lt _ _)).symm
  unfold psiQ4
  rw [hbase_eq, hq2_eq]
  exact hchkZ

lemma checkValidMask16_not_zero {ubLo b v m : ℕ}
    (hchk : checkValidMask16 ubLo b v = true)
    (hm : m < 16)
    (hclean : getQ3Idx q3IdxTbl (b + scatterSideHi m) < CLEAN_Q3_COUNT)
    (hub : getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (b + scatterSideHi m)) ≤ ubLo) :
    Nat.beq (Nat.mod (Nat.div v (2 ^ m)) 2) 0 = false := by
  by_contra hnot
  have htrue : Nat.beq (Nat.mod (Nat.div v (Nat.pow 2 m)) 2) 0 = true := by
    rw [nat_pow_eq]; exact Bool.eq_true_of_not_eq_false hnot
  unfold checkValidMask16 at hchk
  have h1 := List.all_eq_true.mp hchk m (List.mem_range.mpr hm)
  rw [htrue, ite_eq_left rfl] at h1
  simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, nat_add_eq] at h1
  omega

/-- Soundness of `checkOnePair` for a clean `Q₄` mask `m4` whose facet 6 maximizes `ub`:
either `psiQ4 m4 ≤ TARGET_NUM` or `hasAnyB5 (buildQ4Mask loMask pe.pMask he.hiMask) q4B5EdgeLists = true`. -/
theorem checkOnePair_sound {m4 loMask cLo ubLo : ℕ} {pe : PEntry} {he : HiEntry}
    (hclean : ∀ f : Fin 8, isCleanQ3 (facetMask m4 f) = true)
    (hmax : ∀ f : Fin 8,
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) ≤ ubLo)
    (hcLo : cLo = getQ3Idx q3IdxTbl (facetMask m4 6))
    (hubLo : ubLo = getQ3Ub q3UbTbl cLo)
    (hcHi : he.cHi = getQ3Idx q3IdxTbl (facetMask m4 7))
    (hubHi : he.ubHi = getQ3Ub q3UbTbl he.cHi)
    (hsXMin : pe.bXMin + he.hXMin = facetMask m4 0)
    (hsXMax : pe.bXMax + he.hXMax = facetMask m4 1)
    (hsYMin : pe.bYMin + he.hYMin = facetMask m4 2)
    (hsYMax : pe.bYMax + he.hYMax = facetMask m4 3)
    (hsZMin : pe.bZMin + he.hZMin = facetMask m4 4)
    (hsZMax : pe.bZMax + he.hZMax = facetMask m4 5)
    (hvXMin : Nat.beq (Nat.mod (Nat.div pe.vXMin he.pXMin) 2) 0 = false)
    (hvXMax : Nat.beq (Nat.mod (Nat.div pe.vXMax he.pXMax) 2) 0 = false)
    (hvYMin : Nat.beq (Nat.mod (Nat.div pe.vYMin he.pYMin) 2) 0 = false)
    (hvYMax : Nat.beq (Nat.mod (Nat.div pe.vYMax he.pYMax) 2) 0 = false)
    (hvZMin : Nat.beq (Nat.mod (Nat.div pe.vZMin he.pZMin) 2) 0 = false)
    (hvZMax : Nat.beq (Nat.mod (Nat.div pe.vZMax he.pZMax) 2) 0 = false)
    (hchk : checkOnePair polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      loMask cLo ubLo pe he = true) :
    psiQ4 m4 ≤ (TARGET_NUM : ℤ) ∨
      hasAnyB5 (buildQ4Mask loMask pe.pMask he.hiMask) q4B5EdgeLists = true := by
  have hlt : ∀ f : Fin 8, getQ3Idx q3IdxTbl (facetMask m4 f) < CLEAN_Q3_COUNT := fun f =>
    (q3Tables_spec_of_clean (facetMask_lt m4 f) (hclean f)).1
  have hnb : ∀ f : Fin 8, Nat.ble CLEAN_Q3_COUNT (getQ3Idx q3IdxTbl (facetMask m4 f)) = false :=
    fun f => nat_ble_eq_false (by have := hlt f; omega)
  have hnu : ∀ f : Fin 8,
      Nat.blt ubLo (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) = false :=
    fun f => nat_blt_eq_false (by have := hmax f; omega)
  unfold checkOnePair at hchk
  simp only [hvXMin, hvXMax, hvYMin, hvYMax, hvZMin, hvZMax,
    nat_add_eq, hsXMin, hsXMax, hsYMin, hsYMax, hsZMin, hsZMax,
    hnb 0, hnb 1, hnb 2, hnb 3, hnb 4, hnb 5,
    hnu 0, hnu 1, hnu 2, hnu 3, hnu 4, hnu 5,
    Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases htot : ubLo + (he.ubHi + (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 0)) +
      (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 1)) +
      (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 2)) +
      (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 3)) +
      (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 4)) +
       getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 5)))))))) ≤ TARGET_NUM
  · left
    have hub_eq : ∀ f : Fin 8,
        q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask m4 f) =
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 f)) : ℤ) := fun f =>
      (q3Tables_spec_of_clean (facetMask_lt m4 f) (hclean f)).2.2.1.symm
    have hsum_ub : ∑ f : Fin 8, q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask m4 f) ≤
        (TARGET_NUM : ℤ) := by
      simp only [Fin.sum_univ_eight, hub_eq]
      rw [hubLo, hcLo, hubHi, hcHi] at htot
      have htotZ : ((getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 6)) +
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 7)) +
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 0)) +
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 1)) +
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 2)) +
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 3)) +
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 4)) +
           getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask m4 5))))))))) : ℤ) ≤ (TARGET_NUM : ℤ) := by
        exact_mod_cast htot
      linarith
    exact le_trans (q4_ub_bound hclean) hsum_ub
  · rw [nat_ble_eq_false htot] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [hcLo, hcHi] at hchk
    by_cases htl : checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
        (getQ3Idx q3IdxTbl (facetMask m4 0)) (getQ3Idx q3IdxTbl (facetMask m4 1))
        (getQ3Idx q3IdxTbl (facetMask m4 2)) (getQ3Idx q3IdxTbl (facetMask m4 3))
        (getQ3Idx q3IdxTbl (facetMask m4 4)) (getQ3Idx q3IdxTbl (facetMask m4 5))
        (getQ3Idx q3IdxTbl (facetMask m4 6)) (getQ3Idx q3IdxTbl (facetMask m4 7)) = true
    · left; exact checkTightLeaf_sound hclean htl
    · right
      have htlf : checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
          (getQ3Idx q3IdxTbl (facetMask m4 0)) (getQ3Idx q3IdxTbl (facetMask m4 1))
          (getQ3Idx q3IdxTbl (facetMask m4 2)) (getQ3Idx q3IdxTbl (facetMask m4 3))
          (getQ3Idx q3IdxTbl (facetMask m4 4)) (getQ3Idx q3IdxTbl (facetMask m4 5))
          (getQ3Idx q3IdxTbl (facetMask m4 6)) (getQ3Idx q3IdxTbl (facetMask m4 7)) = false :=
        Bool.eq_false_iff.mpr htl
      rw [htlf] at hchk
      simpa using hchk

lemma checkAllHi_mem {loMask cLo ubLo : ℕ} {pe : PEntry} {his : List HiEntry}
    (hchk : checkAllHi polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      loMask cLo ubLo pe his = true)
    {he : HiEntry} (hmem : he ∈ his) :
    checkOnePair polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      loMask cLo ubLo pe he = true := by
  induction his with
  | nil => cases hmem
  | cons h rest ih =>
    simp only [checkAllHi] at hchk
    split at hchk
    · rename_i hhead
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hhead
      · exact ih hchk htail
    · cases hchk

lemma checkAllP_mem {loMask cLo ubLo : ℕ} {his : List HiEntry} {ps : List PEntry}
    (hchk : checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      loMask cLo ubLo his ps = true)
    {pe : PEntry} (hmemP : pe ∈ ps) {he : HiEntry} (hmemH : he ∈ his) :
    checkOnePair polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      loMask cLo ubLo pe he = true := by
  induction ps with
  | nil => cases hmemP
  | cons p rest ih =>
    simp only [checkAllP] at hchk
    split at hchk
    · rename_i hhead
      rcases List.mem_cons.mp hmemP with rfl | htail
      · exact checkAllHi_mem hhead hmemH
      · exact ih hchk htail
    · cases hchk

end HypercubeC10Turan
