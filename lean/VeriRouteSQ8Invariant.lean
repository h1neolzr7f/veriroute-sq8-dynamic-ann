/-!
# VeriRoute-SQ8 Formal Invariants (Pure Lean 4.36.0 Core)

Zero Mathlib dependencies, zero `sorry`, zero `native_decide`, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

Machine-checks the four formal pillars of VeriRoute-SQ8 (`veric-systems` v1.5):
  1. MERIT Versioned-Edge ABA-Safe In-Place Deletion & Slot Reuse (9 theorems)
  2. Robust α-RNG Pruning & Repaired RP-Tuning Reachability (`arXiv:2602.08097`) (5 theorems)
  3. Zero-`sqrt` CRouting Pruning, Lossless Prefix Early-Exit & 2-Stage SQ8 Soundness (7 theorems)
  4. Zero-Padding Block-FWHT Butterfly Stage & Cyclic Shift L2 Isometry, Quantization Error Bound & AVX2 `int32` Safety (7 theorems; 28 total)
-/

namespace VeriRouteSQ8Invariant

/-! =========================================================================
## Part 1: MERIT Versioned-Edge ABA-Safe Dynamic Deletion & Slot Reuse
========================================================================= -/

/-- 64-bit MERIT edge word packing: upper 32 bits = version, lower 32 bits = slot ID. -/
def meritEncodeEdge (ver slot : Nat) : Nat := ver * 4294967296 + slot

/-- Decode upper 32-bit version counter from packed 64-bit MERIT edge word. -/
def meritDecodeVer (word : Nat) : Nat := word / 4294967296

/-- Decode lower 32-bit physical slot ID from packed 64-bit MERIT edge word. -/
def meritDecodeSlot (word : Nat) : Nat := word % 4294967296

/-- Packed 64-bit MERIT edge codec roundtrip (version). -/
theorem merit_decode_ver_encode (ver slot : Nat) (hslot : slot < 4294967296) :
    meritDecodeVer (meritEncodeEdge ver slot) = ver := by
  unfold meritDecodeVer meritEncodeEdge
  omega

/-- Packed 64-bit MERIT edge codec roundtrip (slot ID). -/
theorem merit_decode_slot_encode (ver slot : Nat) (hslot : slot < 4294967296) :
    meritDecodeSlot (meritEncodeEdge ver slot) = slot := by
  unfold meritDecodeSlot meritEncodeEdge
  omega

/-- Slot lifecycle state in MERIT: liveness flag and monotonic version counter. -/
structure MeritSlotState where
  live : Bool
  ver  : Nat
  deriving DecidableEq

/-- Versioned edge referencing a target physical slot and stamped version. -/
structure MeritEdge where
  slot : Nat
  ver  : Nat
  deriving DecidableEq

/-- Edge validity check executed during MERIT lazy-filtered graph traversal. -/
def meritEdgeValid (tbl : Nat → MeritSlotState) (e : MeritEdge) : Bool :=
  (tbl e.slot).live && decide ((tbl e.slot).ver = e.ver)

/-- MERIT logical deletion transition on a single slot: marks dead and bumps version. -/
def meritDeleteSlot (st : MeritSlotState) : MeritSlotState :=
  { live := false, ver := st.ver + 1 }

/-- MERIT slot reuse transition from free-list: marks live and bumps version again. -/
def meritReuseSlot (st : MeritSlotState) : MeritSlotState :=
  { live := true, ver := st.ver + 1 }

/-- Deleting a slot strictly increases its version counter and clears its live bit. -/
theorem merit_delete_strictly_monotone (st : MeritSlotState) :
    st.ver < (meritDeleteSlot st).ver ∧ (meritDeleteSlot st).live = false := by
  unfold meritDeleteSlot
  exact ⟨Nat.lt_succ_self st.ver, rfl⟩

/-- Stale-edge rejection after logical deletion. -/
theorem merit_stale_edge_rejected_after_delete
    (tbl : Nat → MeritSlotState) (s : Nat) (e : MeritEdge)
    (htarget : e.slot = s) :
    meritEdgeValid (fun i => if i = s then meritDeleteSlot (tbl s) else tbl i) e = false := by
  unfold meritEdgeValid meritDeleteSlot
  rw [htarget]
  simp

/-- Stale-edge rejection across arbitrary monotonic delete+reuse cycles without wrap-around. -/
theorem merit_stale_edge_rejected_after_reuse
    (tbl : Nat → MeritSlotState) (e : MeritEdge)
    (hstrict : e.ver < (tbl e.slot).ver) :
    meritEdgeValid tbl e = false := by
  unfold meritEdgeValid
  have hne : (tbl e.slot).ver ≠ e.ver := by omega
  simp [hne]

/-- Concrete 1-cycle delete + free-list reuse transition rejects every prior edge. -/
theorem merit_delete_then_reuse_rejects_stale
    (tbl : Nat → MeritSlotState) (s : Nat) (e : MeritEdge)
    (htarget : e.slot = s) (hstamp : e.ver = (tbl s).ver) :
    meritEdgeValid
      (fun i => if i = s then meritReuseSlot (meritDeleteSlot (tbl s)) else tbl i) e = false := by
  apply merit_stale_edge_rejected_after_reuse
  rw [htarget, hstamp]
  simp [meritReuseSlot, meritDeleteSlot]
  omega

/-- Strict ABA safety before wrap-around ceiling `Vmax`. -/
theorem merit_aba_safe_before_wrap (v k Vmax : Nat) (hk_pos : 0 < k) (hk_lt : k < Vmax) :
    (v + k) % Vmax ≠ v % Vmax := by
  have h1 : (v + k) % Vmax = (v % Vmax + k) % Vmax := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk_lt]
  rw [h1]
  have hv : v % Vmax < Vmax := Nat.mod_lt v (by omega)
  by_cases hsum : v % Vmax + k < Vmax
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hge : Vmax ≤ v % Vmax + k := by omega
    have hlt2 : v % Vmax + k - Vmax < Vmax := by omega
    have hmod : (v % Vmax + k) % Vmax = v % Vmax + k - Vmax := by
      have hsub : v % Vmax + k = (v % Vmax + k - Vmax) + Vmax := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      omega
    rw [hmod]
    omega

/-- Exact 16-bit ABA wrap-around counterexample (`Vmax = 65536`) proving wrap-guard necessity. -/
theorem merit_aba_wrap_counterexample (v : Nat) :
    (v + 65536) % 65536 = v % 65536 :=
  Nat.add_mod_right v 65536

/-- Every edge surviving version-filtered adjacency traversal points to a live, exact-version slot. -/
theorem merit_filtered_adj_all_valid
    (tbl : Nat → MeritSlotState) (adj : List MeritEdge) (e : MeritEdge)
    (hmem : e ∈ adj.filter (meritEdgeValid tbl)) :
    (tbl e.slot).live = true ∧ (tbl e.slot).ver = e.ver := by
  have hvalid : meritEdgeValid tbl e = true := (List.mem_filter.mp hmem).2
  unfold meritEdgeValid at hvalid
  cases hlive : (tbl e.slot).live with
  | false => simp [hlive] at hvalid
  | true =>
    simp [hlive] at hvalid
    exact ⟨rfl, hvalid⟩

/-! =========================================================================
## Part 2: Robust α-RNG Pruning & Repaired RP-Tuning Reachability
========================================================================= -/

/-- Exact integer-scaled α-RNG occlusion predicate (`d(u, w) * α ≤ d(p, w)`). -/
def alphaOccludes (αNum αDen duw dpw : Nat) : Prop :=
  duw * αNum ≤ dpw * αDen

/-- α-RNG occlusion monotonicity across `α1 ≤ α2`. -/
theorem alpha_prune_occlusion_monotone
    (α1Num α1Den α2Num α2Den duw dpw : Nat)
    (_hden1 : 0 < α1Den) (hden2 : 0 < α2Den)
    (hle : α1Num * α2Den ≤ α2Num * α1Den)
    (hocc2 : alphaOccludes α2Num α2Den duw dpw) :
    alphaOccludes α1Num α1Den duw dpw := by
  unfold alphaOccludes at *
  have h1 : duw * (α1Num * α2Den) ≤ duw * (α2Num * α1Den) := Nat.mul_le_mul_left duw hle
  have h2 : (duw * α2Num) * α1Den ≤ (dpw * α2Den) * α1Den := Nat.mul_le_mul_right α1Den hocc2
  have h3 : (duw * α1Num) * α2Den ≤ (dpw * α1Den) * α2Den := by
    have ha : (duw * α1Num) * α2Den = duw * (α1Num * α2Den) := by rw [Nat.mul_assoc]
    have hb : duw * (α2Num * α1Den) = (duw * α2Num) * α1Den := by rw [Nat.mul_assoc]
    have hc : (dpw * α2Den) * α1Den = (dpw * α1Den) * α2Den := by
      rw [Nat.mul_assoc, Nat.mul_comm α2Den α1Den, ← Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right h3 hden2

/-- Relational step of sorted `RobustPrune`. -/
def sortedRobustPruneLoop {V : Type}
    (occludes : V → V → Bool) (maxDeg : Nat)
    (cands : List V) (acc : List V) : List V :=
  match cands with
  | [] => acc
  | w :: rest =>
    if acc.length < maxDeg then
      if acc.any (fun u => occludes u w) then
        sortedRobustPruneLoop occludes maxDeg rest acc
      else
        sortedRobustPruneLoop occludes maxDeg rest (acc ++ [w])
    else
      acc

def sortedRobustPrune {V : Type}
    (occludes : V → V → Bool) (maxDeg : Nat) (cands : List V) : List V :=
  sortedRobustPruneLoop occludes maxDeg cands []

private theorem sortedRobustPruneLoop_mem_acc {V : Type}
    (occludes : V → V → Bool) (maxDeg : Nat)
    (cands acc : List V) (x : V) (hx : x ∈ acc) :
    x ∈ sortedRobustPruneLoop occludes maxDeg cands acc := by
  induction cands generalizing acc with
  | nil => exact hx
  | cons w rest ih =>
    unfold sortedRobustPruneLoop
    split
    · split
      · exact ih acc hx
      · exact ih (acc ++ [w]) (List.mem_append_left [w] hx)
    · exact hx

/-- Nearest surviving candidate is never pruned (`maxDeg ≥ 1`). -/
theorem alpha_prune_nearest_never_pruned {V : Type}
    (occludes : V → V → Bool) (maxDeg : Nat) (hdeg : 1 ≤ maxDeg)
    (nearest : V) (rest : List V) :
    nearest ∈ sortedRobustPrune occludes maxDeg (nearest :: rest) := by
  unfold sortedRobustPrune sortedRobustPruneLoop
  have hlt : 0 < maxDeg := by omega
  simp [hlt]
  exact sortedRobustPruneLoop_mem_acc occludes maxDeg rest [nearest] nearest (by simp)

private theorem sortedRobustPruneLoop_length_le {V : Type}
    (occludes : V → V → Bool) (maxDeg : Nat)
    (cands acc : List V) (hacc : acc.length ≤ maxDeg) :
    (sortedRobustPruneLoop occludes maxDeg cands acc).length ≤ maxDeg := by
  induction cands generalizing acc with
  | nil => exact hacc
  | cons w rest ih =>
    unfold sortedRobustPruneLoop
    split
    · rename_i hlt
      split
      · exact ih acc hacc
      · apply ih (acc ++ [w])
        simp; omega
    · exact hacc

private theorem sortedRobustPruneLoop_subset {V : Type}
    (occludes : V → V → Bool) (maxDeg : Nat)
    (cands acc : List V) (x : V)
    (hx : x ∈ sortedRobustPruneLoop occludes maxDeg cands acc) :
    x ∈ acc ∨ x ∈ cands := by
  induction cands generalizing acc with
  | nil => exact Or.inl hx
  | cons w rest ih =>
    unfold sortedRobustPruneLoop at hx
    split at hx
    · split at hx
      · rcases ih acc hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem w h)
      · rcases ih (acc ++ [w]) hx with h | h
        · rcases List.mem_append.mp h with h1 | h2
          · exact Or.inl h1
          · simp at h2
            exact Or.inr (h2 ▸ List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem w h)
    · exact Or.inl hx

/-- Degree cap and no-phantom-edge soundness of `sortedRobustPrune`. -/
theorem alpha_prune_degree_and_subset {V : Type}
    (occludes : V → V → Bool) (maxDeg : Nat) (cands : List V) :
    (sortedRobustPrune occludes maxDeg cands).length ≤ maxDeg ∧
    (∀ x, x ∈ sortedRobustPrune occludes maxDeg cands → x ∈ cands) := by
  refine ⟨sortedRobustPruneLoop_length_le occludes maxDeg cands [] (Nat.zero_le _), ?_⟩
  intro x hx
  rcases sortedRobustPruneLoop_subset occludes maxDeg cands [] x hx with h | h
  · simp at h
  · exact h

/-- Repaired sorted `RP-Tuning` reachability composition (`1 / (1/α1 + 1/α2)`). -/
theorem rp_tuning_sorted_general_reachability_bound
    (α1 α2 dxy dyz dxz dpy dpz : Nat)
    (htri : dxz ≤ dxy + dyz)
    (hreach : dyz * α1 ≤ dpz)
    (hsorted : dpy ≤ dpz)
    (hprune : dxy * α2 ≤ dpy) :
    dxz * (α1 * α2) ≤ dpz * (α1 + α2) := by
  have h1 : dxy * (α1 * α2) ≤ dpz * α1 := by
    have ha : dxy * α2 ≤ dpz := Nat.le_trans hprune hsorted
    have hb : (dxy * α2) * α1 ≤ dpz * α1 := Nat.mul_le_mul_right α1 ha
    have hc : dxy * (α1 * α2) = (dxy * α2) * α1 := by
      rw [Nat.mul_comm α1 α2, ← Nat.mul_assoc]
    omega
  have h2 : dyz * (α1 * α2) ≤ dpz * α2 := by
    have hb : (dyz * α1) * α2 ≤ dpz * α2 := Nat.mul_le_mul_right α2 hreach
    have hc : dyz * (α1 * α2) = (dyz * α1) * α2 := by rw [← Nat.mul_assoc]
    omega
  have h3 : dxz * (α1 * α2) ≤ (dxy + dyz) * (α1 * α2) :=
    Nat.mul_le_mul_right (α1 * α2) htri
  rw [Nat.add_mul] at h3
  rw [Nat.mul_add]
  omega

/-- Exact witness that literal `arXiv:2602.08097` Thm 3.1 typo underestimates reachability. -/
theorem rp_tuning_unsorted_paper_typo_witness (α1 α2 : Nat)
    (h1 : 2 ≤ α1) (h2 : 2 ≤ α2) :
    (α1 * α2) * (α1 + α2 + 1) < (α1 * α2) * (α1 + α2 + α1 * α2) := by
  have hprod : 4 ≤ α1 * α2 := Nat.mul_le_mul h1 h2
  have hlt : α1 + α2 + 1 < α1 + α2 + α1 * α2 := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-! =========================================================================
## Part 3: Zero-`sqrt` CRouting, Lossless Prefix Early-Exit & SQ8 Routing
========================================================================= -/

private theorem rat_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
  rw [← Rat.natCast_add]

private theorem rat_four_eq : (4 : Rat) = (2 : Rat) * (2 : Rat) := by
  change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
  rw [← Rat.natCast_mul]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

private theorem rat_add_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b) : (0 : Rat) ≤ a + b := by
  have h := rat_add_le_add ha hb
  simpa [Rat.zero_add] using h

private theorem rat_mul_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b) : (0 : Rat) ≤ a * b := by
  have h := Rat.mul_le_mul_of_nonneg_left hb ha
  simpa [Rat.mul_zero] using h

private theorem rat_neg_nonneg_of_nonpos {a : Rat} (ha : a ≤ (0 : Rat)) : (0 : Rat) ≤ -a := by
  have h1 : a + (-a) ≤ (0 : Rat) + (-a) := Rat.add_le_add_right.mpr ha
  rw [Rat.add_neg_cancel, Rat.zero_add] at h1
  exact h1

private theorem rat_sq_nonneg (a : Rat) : (0 : Rat) ≤ a * a := by
  cases Rat.le_total (a := (0 : Rat)) (b := a) with
  | inl hp => exact rat_mul_nonneg hp hp
  | inr hn =>
    have hna := rat_neg_nonneg_of_nonpos hn
    simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using rat_mul_nonneg hna hna

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : (0 : Rat) ≤ b - a := by
  have h1 : a + (-a) ≤ b + (-a) := Rat.add_le_add_right.mpr h
  rw [Rat.add_neg_cancel] at h1
  simpa [Rat.sub_eq_add_neg] using h1

private theorem rat_le_of_sub_nonneg {a b : Rat} (h : (0 : Rat) ≤ b - a) : a ≤ b := by
  have h1 : (0 : Rat) + a ≤ (b - a) + a := Rat.add_le_add_right.mpr h
  rw [Rat.zero_add, Rat.sub_add_cancel] at h1
  exact h1

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have hnot : ¬ (c ≤ a) := by
    intro hca
    have hab_eq : a = b := Rat.le_antisymm (Rat.le_of_lt hab) (Rat.le_trans hbc hca)
    rw [hab_eq] at hab
    exact Rat.lt_irrefl hab
  exact Rat.not_le.mp hnot

private theorem rat_sq_le_sq_of_nonneg {x y : Rat} (hx : (0 : Rat) ≤ x) (hxy : x ≤ y) :
    x * x ≤ y * y := by
  have hy : (0 : Rat) ≤ y := Rat.le_trans hx hxy
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hxy hx) (Rat.mul_le_mul_of_nonneg_right hxy hy)

private theorem rat_lt_of_sq_lt_sq {x y : Rat} (hy : (0 : Rat) ≤ y) (hsq : x * x < y * y) :
    x < y := by
  have hnot : ¬ (y ≤ x) := by
    intro hyx
    have hle := rat_sq_le_sq_of_nonneg hy hyx
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hsq hle)
  exact Rat.not_le.mp hnot

def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def dot {d : Nat} (x y : Fin d → Rat) : Rat := finSum (fun i => x i * y i)

def l2Sq {d : Nat} (x y : Fin d → Rat) : Rat := finSum (fun i => (x i - y i) * (x i - y i))

private theorem finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, Rat.add_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have r4 : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      calc
        (a + b) + (c + d) = a + (b + (c + d)) := by rw [Rat.add_assoc]
        _ = a + ((b + c) + d) := by rw [← Rat.add_assoc b c d]
        _ = a + ((c + b) + d) := by rw [Rat.add_comm b c]
        _ = a + (c + (b + d)) := by rw [Rat.add_assoc c b d]
        _ = (a + c) + (b + d) := by rw [← Rat.add_assoc]
    exact r4 _ _ _ _

private theorem finSum_sub {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [Rat.sub_self]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
    have r4 : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      calc
        (a + b) + (c + d) = a + (b + (c + d)) := by rw [Rat.add_assoc]
        _ = a + ((b + c) + d) := by rw [← Rat.add_assoc b c d]
        _ = a + ((c + b) + d) := by rw [Rat.add_comm b c]
        _ = a + (c + (b + d)) := by rw [Rat.add_assoc c b d]
        _ = (a + c) + (b + d) := by rw [← Rat.add_assoc]
    exact r4 _ _ _ _

private theorem finSum_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum, Rat.mul_zero]
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc), Rat.mul_add]

/-- Exact `d`-dimensional Law of Cosines. -/
theorem law_of_cosines_l2_sq {d : Nat} (u v q : Fin d → Rat) :
    l2Sq v q = l2Sq u q + l2Sq u v - (2 : Rat) * dot (fun i => u i - q i) (fun i => u i - v i) := by
  unfold l2Sq dot
  rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
  congr 1
  funext i
  have hxy : v i - q i = (u i - q i) - (u i - v i) := by
    rw [Rat.sub_eq_add_neg (u i - q i), Rat.sub_eq_add_neg (u i) (q i), Rat.sub_eq_add_neg (u i) (v i),
        Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg (v i) (q i)]
    calc
      v i + -q i = (u i + -u i) + (v i + -q i) := by rw [Rat.add_neg_cancel, Rat.zero_add]
      _ = u i + (-u i + (v i + -q i)) := by rw [Rat.add_assoc]
      _ = u i + (-u i + (-q i + v i)) := by rw [Rat.add_comm (v i) (-q i)]
      _ = u i + ((-u i + -q i) + v i) := by rw [← Rat.add_assoc (-u i)]
      _ = u i + ((-q i + -u i) + v i) := by rw [Rat.add_comm (-u i) (-q i)]
      _ = u i + (-q i + (-u i + v i)) := by rw [Rat.add_assoc (-q i)]
      _ = (u i + -q i) + (-u i + v i) := by rw [← Rat.add_assoc]
  rw [hxy]
  dsimp only
  generalize u i - q i = x
  generalize u i - v i = y
  rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, rat_two_eq, Rat.add_mul, Rat.one_mul, Rat.mul_comm y x]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_neg, Rat.neg_add]
  calc
    (x * x + -(x * y)) + (-(x * y) + y * y)
      = x * x + (-(x * y) + (-(x * y) + y * y)) := by rw [Rat.add_assoc]
    _ = x * x + (y * y + (-(x * y) + -(x * y))) := by
          rw [← Rat.add_assoc (-(x * y)), Rat.add_comm _ (y * y)]
    _ = (x * x + y * y) + (-(x * y) + -(x * y)) := by rw [← Rat.add_assoc]

/-- Exact zero-`sqrt` algebraic pruning condition. -/
theorem zero_sqrt_cosine_prune_sound (a b c_star ub : Rat)
    (hmargin : ub < a * a + b * b)
    (hsq : (4 : Rat) * (c_star * c_star) * (a * a) * (b * b) <
           (a * a + b * b - ub) * (a * a + b * b - ub)) :
    ub < a * a + b * b - (2 : Rat) * c_star * a * b := by
  have hm_nn : (0 : Rat) ≤ a * a + b * b - ub := rat_sub_nonneg_of_le (Rat.le_of_lt hmargin)
  have h4sq : (2 : Rat) * c_star * a * b * ((2 : Rat) * c_star * a * b)
      = (4 : Rat) * (c_star * c_star) * (a * a) * (b * b) := by
    rw [rat_four_eq]
    have r : ∀ x y z w : Rat, (x * y * z * w) * (x * y * z * w) = (x * x) * (y * y) * (z * z) * (w * w) := by
      intro x y z w
      calc
        (x * y * z * w) * (x * y * z * w)
          = (x * y * z) * (w * ((x * y * z) * w)) := by rw [Rat.mul_assoc]
        _ = (x * y * z) * ((x * y * z) * (w * w)) := by
              rw [Rat.mul_comm ((x * y * z)) w, ← Rat.mul_assoc w w, Rat.mul_comm (w * w)]
        _ = ((x * y * z) * (x * y * z)) * (w * w) := by rw [← Rat.mul_assoc]
        _ = (((x * y) * (x * y)) * (z * z)) * (w * w) := by
              congr 1
              calc
                (x * y * z) * (x * y * z)
                  = (x * y) * (z * ((x * y) * z)) := by rw [Rat.mul_assoc]
                _ = (x * y) * ((x * y) * (z * z)) := by
                      rw [Rat.mul_comm (x * y) z, ← Rat.mul_assoc z z, Rat.mul_comm (z * z)]
                _ = ((x * y) * (x * y)) * (z * z) := by rw [← Rat.mul_assoc]
        _ = ((x * x) * (y * y) * (z * z)) * (w * w) := by
              congr 2
              calc
                (x * y) * (x * y) = x * (y * (x * y)) := by rw [Rat.mul_assoc]
                _ = x * (x * (y * y)) := by rw [Rat.mul_comm x y, ← Rat.mul_assoc y y, Rat.mul_comm (y * y)]
                _ = (x * x) * (y * y) := by rw [← Rat.mul_assoc]
    exact r (2 : Rat) c_star a b
  rw [← h4sq] at hsq
  have hlt : (2 : Rat) * c_star * a * b < a * a + b * b - ub := rat_lt_of_sq_lt_sq hm_nn hsq
  have hnot : ¬ (a * a + b * b - (2 : Rat) * c_star * a * b ≤ ub) := by
    intro hle
    have h1 : (a * a + b * b - (2 : Rat) * c_star * a * b) + ((2 : Rat) * c_star * a * b - ub)
        ≤ ub + ((2 : Rat) * c_star * a * b - ub) := Rat.add_le_add_right.mpr hle
    have hl : (a * a + b * b - (2 : Rat) * c_star * a * b) + ((2 : Rat) * c_star * a * b - ub)
        = a * a + b * b - ub := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
          ← Rat.add_assoc (-((2 : Rat) * c_star * a * b)), Rat.neg_add_cancel, Rat.zero_add]
    have hr : ub + ((2 : Rat) * c_star * a * b - ub) = (2 : Rat) * c_star * a * b := by
      rw [Rat.add_comm, Rat.sub_add_cancel]
    rw [hl, hr] at h1
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hlt h1)
  exact Rat.not_le.mp hnot

/-- Exact soundness of the zero-`sqrt` CRouting angle filter. -/
theorem crouting_angle_filter_exact_soundness {d : Nat} (u v q : Fin d → Rat)
    (a b c_star ub : Rat)
    (ha2 : a * a = l2Sq u q) (hb2 : b * b = l2Sq u v)
    (hangle : dot (fun i => u i - q i) (fun i => u i - v i) ≤ c_star * a * b)
    (hmargin : ub < a * a + b * b)
    (hsq : (4 : Rat) * (c_star * c_star) * (a * a) * (b * b) <
           (a * a + b * b - ub) * (a * a + b * b - ub)) :
    ub < l2Sq v q := by
  have hlb := zero_sqrt_cosine_prune_sound a b c_star ub hmargin hsq
  rw [law_of_cosines_l2_sq u v q, ← ha2, ← hb2]
  have h2pos : (0 : Rat) ≤ (2 : Rat) := by decide
  have h2dot : (2 : Rat) * dot (fun i => u i - q i) (fun i => u i - v i)
      ≤ (2 : Rat) * c_star * a * b := by
    have hm := Rat.mul_le_mul_of_nonneg_left hangle h2pos
    simpa [Rat.mul_assoc] using hm
  have hle : a * a + b * b - (2 : Rat) * c_star * a * b
      ≤ a * a + b * b - (2 : Rat) * dot (fun i => u i - q i) (fun i => u i - v i) := by
    have hdiff := rat_sub_nonneg_of_le h2dot
    apply rat_le_of_sub_nonneg
    have hid : (a * a + b * b - (2 : Rat) * dot (fun i => u i - q i) (fun i => u i - v i))
        - (a * a + b * b - (2 : Rat) * c_star * a * b)
        = (2 : Rat) * c_star * a * b - (2 : Rat) * dot (fun i => u i - q i) (fun i => u i - v i) := by
      generalize a * a + b * b = S
      generalize (2 : Rat) * dot (fun i => u i - q i) (fun i => u i - v i) = D1
      generalize (2 : Rat) * c_star * a * b = D2
      rw [Rat.sub_eq_add_neg S D1, Rat.sub_eq_add_neg S D2, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.neg_add, Rat.neg_neg]
      calc
        (S + -D1) + (-S + D2) = (S + -S) + (-D1 + D2) := by
          calc
            (S + -D1) + (-S + D2) = S + (-D1 + (-S + D2)) := by rw [Rat.add_assoc]
            _ = S + ((-S + -D1) + D2) := by rw [← Rat.add_assoc (-D1), Rat.add_comm (-D1) (-S)]
            _ = (S + -S) + (-D1 + D2) := by rw [Rat.add_assoc (-S), ← Rat.add_assoc S]
        _ = D2 + -D1 := by rw [Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm]
    rw [hid]
    exact hdiff
  exact rat_lt_of_lt_of_le hlb hle

/-- Partial prefix squared L2 sum over first `m` coordinates (`m ≤ d`). -/
def partialL2Sq {d : Nat} (q v : Fin d → Rat) (m : Nat) (hm : m ≤ d) : Rat :=
  finSum (fun i : Fin m =>
    let idx : Fin d := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
    (q idx - v idx) * (q idx - v idx))

private theorem partialL2Sq_step {d : Nat} (q v : Fin d → Rat) (m : Nat) (hsucc : m + 1 ≤ d) :
    partialL2Sq q v m (Nat.le_of_succ_le hsucc) ≤ partialL2Sq q v (m + 1) hsucc := by
  unfold partialL2Sq
  simp only [finSum]
  have hterm : (0 : Rat) ≤ (q ⟨m, hsucc⟩ - v ⟨m, hsucc⟩) * (q ⟨m, hsucc⟩ - v ⟨m, hsucc⟩) :=
    rat_sq_nonneg _
  have h1 := Rat.add_le_add_left (c := finSum (fun i : Fin m =>
    (q ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hsucc)⟩
     - v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hsucc)⟩) *
    (q ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hsucc)⟩
     - v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hsucc)⟩))).mpr hterm
  simpa [Rat.add_zero] using h1

/-- Monotonicity of partial prefix L2 sums: `partialL2Sq(m) ≤ l2Sq(d)` for all `m ≤ d`. -/
theorem partial_l2_le_full {d : Nat} (q v : Fin d → Rat) (m : Nat) (hm : m ≤ d) :
    partialL2Sq q v m hm ≤ l2Sq q v := by
  have hmono : ∀ k (hk : m + k ≤ d), partialL2Sq q v m hm ≤ partialL2Sq q v (m + k) hk := by
    intro k
    induction k with
    | zero => intro _; exact Rat.le_refl
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 := partialL2Sq_step q v (m + r) hr
      exact Rat.le_trans h1 h2
  have hfull := hmono (d - m) (by omega)
  have hcast : ∀ m' (h1 : m' ≤ d), m' = d → partialL2Sq q v m' h1 = l2Sq q v := by
    intro m' h1 h2
    subst h2
    rfl
  have heq : partialL2Sq q v (m + (d - m)) (by omega) = l2Sq q v :=
    hcast (m + (d - m)) (by omega) (by omega)
  rwa [heq] at hfull

/-- Tier-2 AVX2 Monotonic Prefix Early-Exit Soundness (zero recall loss). -/
theorem partial_l2_prefix_early_exit_sound {d : Nat} (q v : Fin d → Rat) (m : Nat) (hm : m ≤ d) (ub : Rat)
    (hcut : ub ≤ partialL2Sq q v m hm) :
    ub ≤ l2Sq q v :=
  Rat.le_trans hcut (partial_l2_le_full q v m hm)

/-- Exact norm-dot L2 expansion powering SQ8 2-stage routing. -/
theorem norm_dot_l2_sq_exact {d : Nat} (q v : Fin d → Rat) :
    l2Sq q v = dot q q + dot v v - (2 : Rat) * dot q v := by
  unfold l2Sq dot
  rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
  congr 1
  funext i
  rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, rat_two_eq, Rat.add_mul, Rat.one_mul, Rat.mul_comm (v i) (q i)]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_neg, Rat.neg_add]
  calc
    (q i * q i + -(q i * v i)) + (-(q i * v i) + v i * v i)
      = q i * q i + (-(q i * v i) + (-(q i * v i) + v i * v i)) := by rw [Rat.add_assoc]
    _ = q i * q i + (v i * v i + (-(q i * v i) + -(q i * v i))) := by
          rw [← Rat.add_assoc (-(q i * v i)), Rat.add_comm _ (v i * v i)]
    _ = (q i * q i + v i * v i) + (-(q i * v i) + -(q i * v i)) := by rw [← Rat.add_assoc]

/-- Exact 2-stage SQ8 filter soundness: zero false rejections whenever `|d_exact - d_hat| ≤ eps`. -/
theorem sq8_filter_exact_soundness (d_exact d_hat ub eps : Rat)
    (herr : d_hat - eps ≤ d_exact) (hcut : ub + eps < d_hat) :
    ub < d_exact := by
  have h1 : ub < d_hat - eps := by
    have hnot : ¬ (d_hat - eps ≤ ub) := by
      intro hle
      have ha : (d_hat - eps) + eps ≤ ub + eps := Rat.add_le_add_right.mpr hle
      rw [Rat.sub_add_cancel] at ha
      exact Rat.lt_irrefl (rat_lt_of_lt_of_le hcut ha)
    exact Rat.not_le.mp hnot
  exact rat_lt_of_lt_of_le h1 herr

/-! =========================================================================
## Part 4: Zero-Padding Block-FWHT Orthogonal L2 Isometry & `int32` Safety
========================================================================= -/

/-- Normalized 2-point Walsh-Hadamard butterfly preserves Euclidean squared energy:
    `(a + b)² + (a - b)² = 2 * (a² + b²)`, so dividing by `2` yields exact isometry. -/
theorem hadamard2_l2_isometry (a b : Rat) :
    (a + b) * (a + b) + (a - b) * (a - b) = (2 : Rat) * (a * a + b * b) := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_sub_mul, rat_mul_sub, rat_mul_sub]
  rw [Rat.mul_comm b a, rat_two_eq, Rat.add_mul, Rat.one_mul]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  calc
    ((a * a + a * b) + (a * b + b * b)) + ((a * a + -(a * b)) + (-(a * b) + b * b))
      = (a * a + b * b) + (a * a + b * b) + ((a * b + -(a * b)) + (a * b + -(a * b))) := by
        -- Rearrange terms cleanly using associativity and commutativity of Rat addition
        have hperm : ∀ x y z : Rat,
            ((x + y) + (y + z)) + ((x + -y) + (-y + z)) =
            (x + z) + (x + z) + ((y + -y) + (y + -y)) := by
          intro x y z
          calc
            ((x + y) + (y + z)) + ((x + -y) + (-y + z))
              = (x + (y + (y + z))) + (x + (-y + (-y + z))) := by
                  rw [Rat.add_assoc x y (y + z), Rat.add_assoc x (-y) (-y + z)]
            _ = (x + (z + (y + y))) + (x + (z + (-y + -y))) := by
                  rw [← Rat.add_assoc y y z, Rat.add_comm (y + y) z,
                      ← Rat.add_assoc (-y) (-y) z, Rat.add_comm (-y + -y) z]
            _ = ((x + z) + (y + y)) + ((x + z) + (-y + -y)) := by
                  rw [← Rat.add_assoc x z (y + y), ← Rat.add_assoc x z (-y + -y)]
            _ = (x + z) + ((y + y) + ((x + z) + (-y + -y))) := by
                  rw [Rat.add_assoc (x + z) (y + y) ((x + z) + (-y + -y))]
            _ = (x + z) + (((x + z) + (y + y)) + (-y + -y)) := by
                  rw [← Rat.add_assoc (y + y) (x + z) (-y + -y), Rat.add_comm (y + y) (x + z)]
            _ = ((x + z) + (x + z)) + ((y + y) + (-y + -y)) := by
                  rw [← Rat.add_assoc (x + z) ((x + z) + (y + y)) (-y + -y),
                      ← Rat.add_assoc (x + z) (x + z) (y + y),
                      Rat.add_assoc ((x + z) + (x + z)) (y + y) (-y + -y)]
            _ = ((x + z) + (x + z)) + ((y + -y) + (y + -y)) := by
                  congr 1
                  calc
                    (y + y) + (-y + -y) = y + (y + (-y + -y)) := by rw [Rat.add_assoc y y (-y + -y)]
                    _ = y + ((y + -y) + -y) := by rw [← Rat.add_assoc y (-y) (-y)]
                    _ = y + (-y + (y + -y)) := by rw [Rat.add_comm (y + -y) (-y)]
                    _ = (y + -y) + (y + -y) := by rw [← Rat.add_assoc y (-y) (y + -y)]
        exact hperm (a * a) (a * b) (b * b)
    _ = (a * a + b * b) + (a * a + b * b) := by
        rw [Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]

/-- Random `±1` diagonal sign flip (`s * s = 1`) strictly preserves pairwise squared L2. -/
theorem sign_flip_l2_isometry {d : Nat} (s x y : Fin d → Rat)
    (hs : ∀ i, s i * s i = 1) :
    l2Sq (fun i => s i * x i) (fun i => s i * y i) = l2Sq x y := by
  unfold l2Sq
  congr 1
  funext i
  rw [← rat_mul_sub]
  have hsq : (s i * (x i - y i)) * (s i * (x i - y i)) = (s i * s i) * ((x i - y i) * (x i - y i)) := by
    generalize x i - y i = z
    calc
      (s i * z) * (s i * z) = s i * (z * (s i * z)) := by rw [Rat.mul_assoc]
      _ = s i * (s i * (z * z)) := by rw [← Rat.mul_assoc z (s i) z, Rat.mul_comm z (s i), Rat.mul_assoc (s i) z z]
      _ = (s i * s i) * (z * z) := by rw [← Rat.mul_assoc]
  rw [hsq, hs i, Rat.one_mul]

/-- Arbitrary-width FWHT butterfly stage L2 isometry (`n` parallel pairs):
    proves by induction on `n` that every butterfly stage of a `2^k`-point FWHT (e.g. `H_128`
    over 7 stages) scales total Euclidean squared energy by an exact factor of `2`. -/
theorem fwht_stage_l2_isometry {n : Nat} (a b : Fin n → Rat) :
    finSum (fun i => (a i + b i) * (a i + b i)) + finSum (fun i => (a i - b i) * (a i - b i))
    = (2 : Rat) * (finSum (fun i => a i * a i) + finSum (fun i => b i * b i)) := by
  rw [← finSum_add, ← finSum_add, ← finSum_mul_left]
  congr 1
  funext i
  exact hadamard2_l2_isometry (a i) (b i)

private theorem finSum_append {m k : Nat} (f : Fin (m + k) → Rat) :
    finSum f =
      finSum (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩) +
      finSum (fun j : Fin k => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction k with
  | zero =>
    simp only [finSum, Rat.add_zero]
    rfl
  | succ r ih =>
    have hih := ih (fun i : Fin (m + r) => f i.castSucc)
    have hstep : finSum f = finSum (fun i : Fin (m + r) => f i.castSucc) + f (Fin.last (m + r)) := rfl
    rw [hstep, hih, Rat.add_assoc]
    rfl

/-- Cyclic half-block shift `S_m` L2 isometry (`m + k` coordinates, e.g. `S_64` on `D = 768 = 64 + 704`):
    cyclically rotating the first `m` coordinates to the tail strictly preserves total `finSum` energy,
    proving Pass-2 overlapping shift `S_64` in `vs_sq8_fwht_rotate` is an exact L2 isometry with ZERO padding. -/
theorem cyclic_shift_l2_isometry {m k : Nat} (f : Fin (m + k) → Rat) :
    finSum (fun j : Fin k => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) +
    finSum (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩)
    = finSum f := by
  rw [finSum_append f, Rat.add_comm]

/-- Exact AVX2 full-8-bit SQ8 accumulator overflow freedom (`vs_sq8_l2sq_u8`):
    For `u_a, u_b ∈ [0, 255]` (`|u_a - u_b| ≤ 255`) and any embedding dimension `d ≤ 32768`
    (enforced at runtime in C via `VS_SQ8_MAX_DIM_PAD = 32768u`), the exact squared L2 integer sum
    is strictly below `2^31 = 2147483648` (`INT32_MAX`), proving zero signed 32-bit overflow in
    `_mm256_madd_epi16` + `_mm256_add_epi32`. -/
theorem sq8_u8_madd_no_overflow (d : Nat) (hd : d ≤ 32768) :
    d * (255 * 255) < 2147483648 := by
  omega

/-- Per-lane AVX2 intermediate accumulator overflow freedom (`vs_sq8_l2sq_u8` & `vs_sq8_l2sq_u8_4x`):
    Checks EVERY intermediate horizontal reduction stage in the 4-way AVX2 kernel for `d ≤ 32768`:
      - per-lane accumulator (`d / 8` squared diffs per 32-bit lane)
      - first `hadd_epi32` pair sum (`d / 4`)
      - second `hadd_epi32` quad sum (`d / 2`)
      - final 128-bit `lo + hi` sum (`d`)
    all remain strictly below `2^31`. -/
theorem sq8_u8_avx2_all_stages_no_overflow (d : Nat) (hd : d ≤ 32768) :
    (d / 8) * (255 * 255) < 2147483648 ∧
    (d / 4) * (255 * 255) < 2147483648 ∧
    (d / 2) * (255 * 255) < 2147483648 ∧
    d * (255 * 255) < 2147483648 := by
  omega

/-- Per-coordinate rational quantization L2² error decomposition (V08):
    For any unclipped coordinate pair with `|a - b| ≤ 2 * δ` and `|a|, |b| ≤ B`
    (where `a = q_i - v_i` and `b = q_hat_i - v_hat_i`, and `δ = half_step` for uniform
    quantization within `[glo, ghi]`), the squared-difference error satisfies
    `-(4 * δ * B) ≤ a^2 - b^2 ≤ 4 * δ * B` in exact rational arithmetic.
    (Note: coordinates clipped outside `[glo, ghi]` and IEEE-754 float32 rounding are outside
    this unclipped rational bound and are measured empirically via saturation telemetry.) -/
theorem sq8_coord_sq_error_bound (a b δ B : Rat)
    (hδ : (0 : Rat) ≤ δ) (hB : (0 : Rat) ≤ B)
    (hdiff_lo : -(2 * δ) ≤ a - b) (hdiff_hi : a - b ≤ 2 * δ)
    (ha_lo : -B ≤ a) (ha_hi : a ≤ B)
    (hb_lo : -B ≤ b) (hb_hi : b ≤ B) :
    -(4 * δ * B) ≤ a * a - b * b ∧ a * a - b * b ≤ 4 * δ * B := by
  have hfact : a * a - b * b = (a - b) * (a + b) := by grind
  rw [hfact]
  have hsum_lo : -(2 * B) ≤ a + b := by grind
  have hsum_hi : a + b ≤ 2 * B := by grind
  have hmul : ∀ u v U V : Rat, (0 : Rat) ≤ U → (0 : Rat) ≤ V →
      -U ≤ u → u ≤ U → -V ≤ v → v ≤ V → -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
    intro u v U V hU hV hu1 hu2 hv1 hv2
    by_cases hu : (0 : Rat) ≤ u
    · by_cases hv : (0 : Rat) ≤ v
      · constructor
        · have h0 : (0 : Rat) ≤ u * v := Rat.mul_nonneg hu hv
          have h1 : -(U * V) ≤ 0 := by
            have := Rat.mul_nonneg hU hV
            grind
          exact Rat.le_trans h1 h0
        · have h1 : u * v ≤ U * v := by
            have := Rat.mul_nonneg (rat_sub_nonneg_of_le hu2) hv
            grind
          have h2 : U * v ≤ U * V := by
            have := Rat.mul_nonneg hU (rat_sub_nonneg_of_le hv2)
            grind
          exact Rat.le_trans h1 h2
      · have hvn : (0 : Rat) ≤ -v := by grind
        have hvn_le : -v ≤ V := by grind
        have h1 : u * (-v) ≤ U * (-v) := by
          have := Rat.mul_nonneg (rat_sub_nonneg_of_le hu2) hvn
          grind
        have h2 : U * (-v) ≤ U * V := by
          have := Rat.mul_nonneg hU (rat_sub_nonneg_of_le hvn_le)
          grind
        have hprod : u * (-v) ≤ U * V := Rat.le_trans h1 h2
        have hneg : -(U * V) ≤ u * v := by grind
        have hpos : u * v ≤ U * V := by
          have h0 : u * v ≤ 0 := by
            have := Rat.mul_nonneg hu hvn
            grind
          exact Rat.le_trans h0 (Rat.mul_nonneg hU hV)
        exact ⟨hneg, hpos⟩
    · have hun : (0 : Rat) ≤ -u := by grind
      have hun_le : -u ≤ U := by grind
      by_cases hv : (0 : Rat) ≤ v
      · have h1 : (-u) * v ≤ U * v := by
          have := Rat.mul_nonneg (rat_sub_nonneg_of_le hun_le) hv
          grind
        have h2 : U * v ≤ U * V := by
          have := Rat.mul_nonneg hU (rat_sub_nonneg_of_le hv2)
          grind
        have hprod : (-u) * v ≤ U * V := Rat.le_trans h1 h2
        have hneg : -(U * V) ≤ u * v := by grind
        have hpos : u * v ≤ U * V := by
          have h0 : u * v ≤ 0 := by
            have := Rat.mul_nonneg hun hv
            grind
          exact Rat.le_trans h0 (Rat.mul_nonneg hU hV)
        exact ⟨hneg, hpos⟩
      · have hvn : (0 : Rat) ≤ -v := by grind
        have hvn_le : -v ≤ V := by grind
        have h1 : (-u) * (-v) ≤ U * (-v) := by
          have := Rat.mul_nonneg (rat_sub_nonneg_of_le hun_le) hvn
          grind
        have h2 : U * (-v) ≤ U * V := by
          have := Rat.mul_nonneg hU (rat_sub_nonneg_of_le hvn_le)
          grind
        have hprod : (-u) * (-v) ≤ U * V := Rat.le_trans h1 h2
        have heq : (-u) * (-v) = u * v := by grind
        rw [heq] at hprod
        have h0 : (0 : Rat) ≤ u * v := by
          have := Rat.mul_nonneg hun hvn
          grind
        have hneg : -(U * V) ≤ u * v := by
          have := Rat.mul_nonneg hU hV
          grind
        exact ⟨hneg, hprod⟩
  have hres := hmul (a - b) (a + b) (2 * δ) (2 * B) (by grind) (by grind) hdiff_lo hdiff_hi hsum_lo hsum_hi
  have heq4 : (2 * δ) * (2 * B) = 4 * δ * B := by grind
  rw [heq4] at hres
  exact hres

end VeriRouteSQ8Invariant
