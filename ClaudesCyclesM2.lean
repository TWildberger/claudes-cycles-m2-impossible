module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases

/-!
# Proof of `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` (`0` `sorry`, `0` `native_decide`)

Proves Aubert and Schneider's (1982) impossibility theorem for the `m = 2` case of Donald Knuth's
*Claude's Cycles* (2026): the `24` directed arcs of the binary `3`-cube digraph on `(ZMod 2)³`
cannot be partitioned into three edge-disjoint directed Hamiltonian `8`-cycles.

## Proof Architecture
1. **Single-Cycle Orbit Bijection (`perm_pow_ne_self`, `perm_orbit_bijective`, `perm_pow_eight`):**
   Using `Equiv.Perm.IsCycle.sameCycle`, any single cycle `σ : Equiv.Perm ((ZMod 2)³)` with
   `σ.support = Finset.univ` satisfies `(σ ^ k) v ≠ v` for `0 < k < 8`, `(σ ^ 8) v = v`, and
   `i : Fin 8 ↦ (σ ^ (i : ℕ)) v` is a bijection `Fin 8 → (ZMod 2)³`.
2. **Non-Backtracking `7`-Bit Walk Parameterization (`Walk7`):**
   Because `bumpAt b (bumpAt b v) = v` in `(ZMod 2)³` and `σ (σ v) ≠ v` (`k = 2`), consecutive
   step directions along any directed Hamiltonian cycle satisfy `d_{k+1} ≠ d_k`. Thus every
   directed Hamiltonian `8`-cycle starting with `v₀ → bumpAt c v₀` (`v₀ = (0, 0, 0)`) is encoded
   by a `7`-bit non-backtracking word `w ∈ Walk7` (`2^7 = 128` candidates, of which exactly `4`
   close a duplicate-free `8`-cycle).
3. **Four-Vertex Face Obstruction on `F₀ = {v | v 0 = 0}` (`no_valid_triple`):**
   Relabeling the three cycles by their unique outgoing arcs at `v₀`, their three `7`-bit encodings
   `(w₀, w₁, w₂)` must assign pairwise-distinct outgoing directions at every vertex of the
   `4`-vertex face `F₀ = {(0,0,0), (0,0,1), (0,1,0), (0,1,1)}`, which pure kernel `decide`
   (`0` `Lean.ofReduceBool` / `0` `native_decide`) refutes across all `4 × 4 × 4 = 64` valid triples.
-/

@[expose] public section

namespace ClaudesCyclesM2

abbrev Vertex (m : ℕ) := Fin 3 → ZMod m

def bumpAt {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) : Vertex m :=
  Function.update v b (v b + 1)

def cubeAdj {m : ℕ} [NeZero m] (u v : Vertex m) : Prop :=
  ∃ b : Fin 3, bumpAt b u = v

def IsDirectedHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (σ : Equiv.Perm V) : Prop :=
  (∀ v, adj v (σ v)) ∧ σ.IsCycle ∧ σ.support = Finset.univ

def HasHamiltonianArcDecomposition (m : ℕ) [NeZero m] : Prop :=
  ∃ σ : Fin 3 → Equiv.Perm (Vertex m),
    (∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := m)) (σ c)) ∧
    (∀ v : Vertex m, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)

abbrev V2 := Vertex 2

def vZero : V2 := fun _ => 0

def mkV (x y z : ZMod 2) : V2
  | 0 => x
  | 1 => y
  | 2 => z

lemma card_V2 : Fintype.card V2 = 8 := by
  simp [V2, Vertex]

lemma bumpAt_two_involutive (b : Fin 3) (v : V2) :
    bumpAt b (bumpAt b v) = v := by
  ext i
  by_cases h : i = b
  · subst h
    simp only [bumpAt, Function.update_self, add_assoc]
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h2, add_zero]
  · simp [bumpAt, Function.update_of_ne h]

lemma bumpAt_two_injective (v : V2) :
    Function.Injective (fun b : Fin 3 => bumpAt b v) := by
  intro b₁ b₂ h
  by_contra hne
  have hb : bumpAt b₁ v b₁ = bumpAt b₂ v b₁ := congrFun h b₁
  simp only [bumpAt, Function.update_self, Function.update_of_ne hne] at hb
  have h10 : (1 : ZMod 2) = 0 := by
    have hsub := congrArg (fun x => x - v b₁) hb
    simp at hsub
  exact absurd h10 (by decide)

/-! ## 1. Orbit Structure of Full-Support Cycles on `(ZMod 2)³` -/

lemma perm_ne_self {σ : Equiv.Perm V2} (hsupp : σ.support = Finset.univ) (v : V2) :
    σ v ≠ v :=
  Equiv.Perm.mem_support.mp (by simp [hsupp])

lemma perm_pow_ne_self {σ : Equiv.Perm V2} (hcyc : σ.IsCycle)
    (hsupp : σ.support = Finset.univ) (v : V2) {k : ℕ} (hk0 : 0 < k) (hk8 : k < 8) :
    (σ ^ k) v ≠ v := by
  intro hfix
  have hpow1 : σ ^ k = 1 := by
    ext y
    obtain ⟨m, rfl⟩ := hcyc.sameCycle (perm_ne_self hsupp v) (perm_ne_self hsupp y)
    simp only [Equiv.Perm.one_apply]
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, zpow_natCast, hfix]
  have hsurj : Function.Surjective (fun j : Fin k => (σ ^ (j : ℕ)) v) := by
    intro y
    obtain ⟨m, rfl⟩ := hcyc.sameCycle (perm_ne_self hsupp v) (perm_ne_self hsupp y)
    have hk_int : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk0
    have hrem_nn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (ne_of_gt hk_int)
    have hrem_lt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m hk_int
    let r : ℕ := (m % (k : ℤ)).toNat
    have hr_cast : (r : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg hrem_nn
    have hr_lt : r < k := by
      have : (r : ℤ) < (k : ℤ) := hr_cast.trans_lt hrem_lt
      exact Int.lt_of_ofNat_lt_ofNat this
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hdiv : m = (k : ℤ) * (m / (k : ℤ)) + (r : ℤ) := by
      rw [hr_cast]
      exact (Int.mul_ediv_add_emod m (k : ℤ)).symm
    conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply]
    have hkill : σ ^ ((k : ℤ) * (m / (k : ℤ))) = 1 := by
      rw [zpow_mul, zpow_natCast, hpow1, one_zpow]
    rw [hkill, Equiv.Perm.one_apply, zpow_natCast]
  have hcard := Fintype.card_le_of_surjective _ hsurj
  rw [card_V2, Fintype.card_fin] at hcard
  omega

lemma perm_two_ne_self {σ : Equiv.Perm V2} (hcyc : σ.IsCycle)
    (hsupp : σ.support = Finset.univ) (v : V2) :
    σ (σ v) ≠ v := by
  have h := perm_pow_ne_self hcyc hsupp v (k := 2) (by omega) (by omega)
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

lemma perm_orbit_injective {σ : Equiv.Perm V2} (hcyc : σ.IsCycle)
    (hsupp : σ.support = Finset.univ) (v : V2) :
    Function.Injective (fun i : Fin 8 => (σ ^ (i : ℕ)) v) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hd : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_of_le hlt.le).symm
    have heq : (σ ^ (i : ℕ)) ((σ ^ ((j : ℕ) - (i : ℕ))) v) = (σ ^ (i : ℕ)) v := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hd]
      exact hij.symm
    have hfix := (σ ^ (i : ℕ)).injective heq
    exact perm_pow_ne_self hcyc hsupp v (by omega) (by omega) hfix
  · have hd : (i : ℕ) = (j : ℕ) + ((i : ℕ) - (j : ℕ)) := (Nat.add_sub_of_le hgt.le).symm
    have heq : (σ ^ (j : ℕ)) ((σ ^ ((i : ℕ) - (j : ℕ))) v) = (σ ^ (j : ℕ)) v := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hd]
      exact hij
    have hfix := (σ ^ (j : ℕ)).injective heq
    exact perm_pow_ne_self hcyc hsupp v (by omega) (by omega) hfix

lemma perm_orbit_bijective {σ : Equiv.Perm V2} (hcyc : σ.IsCycle)
    (hsupp : σ.support = Finset.univ) (v : V2) :
    Function.Bijective (fun i : Fin 8 => (σ ^ (i : ℕ)) v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨perm_orbit_injective hcyc hsupp v, by rw [Fintype.card_fin, card_V2]⟩

lemma perm_pow_eight {σ : Equiv.Perm V2} (hcyc : σ.IsCycle)
    (hsupp : σ.support = Finset.univ) (v : V2) :
    (σ ^ 8) v = v := by
  obtain ⟨i, hi⟩ := (perm_orbit_bijective hcyc hsupp v).2 ((σ ^ 8) v)
  by_cases hi0 : (i : ℕ) = 0
  · simp only [hi0, pow_zero, Equiv.Perm.one_apply] at hi
    exact hi.symm
  · exfalso
    have hi_lt : (i : ℕ) < 8 := i.isLt
    have hd : 8 = (i : ℕ) + (8 - (i : ℕ)) := (Nat.add_sub_of_le hi_lt.le).symm
    have heq : (σ ^ (i : ℕ)) ((σ ^ (8 - (i : ℕ))) v) = (σ ^ (i : ℕ)) v := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hd]
      exact hi.symm
    have hfix := (σ ^ (i : ℕ)).injective heq
    exact perm_pow_ne_self hcyc hsupp v (by omega) (by omega) hfix

/-! ## 2. Computable Non-Backtracking `7`-Bit Walk Representation -/

def veq (u v : V2) : Bool :=
  (u 0 == v 0) && (u 1 == v 1) && (u 2 == v 2)

lemma veq_eq_true_iff {u v : V2} : veq u v = true ↔ u = v := by
  constructor
  · intro h
    simp only [veq, Bool.and_eq_true, beq_iff_eq] at h
    ext i
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · rintro rfl
    simp [veq]

lemma veq_self (v : V2) : veq v v = true :=
  veq_eq_true_iff.mpr rfl

lemma veq_eq_false_of_ne {u v : V2} (hne : u ≠ v) : veq u v = false := by
  cases h : veq u v
  · rfl
  · exact False.elim (hne (veq_eq_true_iff.mp h))

def memB (v : V2) : List V2 → Bool
  | [] => false
  | x :: xs => veq v x || memB v xs

lemma memB_eq_false_of_forall_ne {v : V2} :
    ∀ {xs : List V2}, (∀ x ∈ xs, v ≠ x) → memB v xs = false
  | [], _ => rfl
  | x :: xs, h => by
    simp only [memB, Bool.or_eq_false_iff]
    exact ⟨veq_eq_false_of_ne (h x (List.mem_cons_self ..)),
      memB_eq_false_of_forall_ne fun y hy => h y (List.mem_cons_of_mem x hy)⟩

def nodupB : List V2 → Bool
  | [] => true
  | x :: xs => !(memB x xs) && nodupB xs

lemma nodupB_of_nodup : ∀ {xs : List V2}, xs.Nodup → nodupB xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    have hm : memB x xs = false :=
      memB_eq_false_of_forall_ne fun y hy hxy => h.1 (hxy ▸ hy)
    simp [nodupB, hm, nodupB_of_nodup h.2]

def nextDir (b : Fin 3) (bit : Bool) : Fin 3 :=
  match b, bit with
  | 0, false => 1
  | 0, true  => 2
  | 1, false => 0
  | 1, true  => 2
  | 2, false => 0
  | 2, true  => 1

lemma exists_bit_nextDir {b₁ b₂ : Fin 3} (hne : b₂ ≠ b₁) :
    ∃ bit : Bool, nextDir b₁ bit = b₂ := by
  fin_cases b₁ <;> fin_cases b₂ <;>
    first
    | contradiction
    | exact ⟨false, rfl⟩
    | exact ⟨true, rfl⟩

abbrev Walk7 := Bool × Bool × Bool × Bool × Bool × Bool × Bool

def tracePairsAux : V2 → Fin 3 → List Bool → (List (V2 × Fin 3) × V2)
  | v, b, [] => ([(v, b)], bumpAt b v)
  | v, b, bit :: bits =>
    let v' := bumpAt b v
    let b' := nextDir b bit
    let res := tracePairsAux v' b' bits
    ((v, b) :: res.1, res.2)

def walkTrace (c : Fin 3) (w : Walk7) : List (V2 × Fin 3) × V2 :=
  let (b1, b2, b3, b4, b5, b6, b7) := w
  tracePairsAux vZero c [b1, b2, b3, b4, b5, b6, b7]

def isValidWalk (c : Fin 3) (w : Walk7) : Bool :=
  let tr := walkTrace c w
  veq tr.2 vZero && nodupB (tr.1.map Prod.fst)

def lookupDir (v : V2) : List (V2 × Fin 3) → Fin 3
  | [] => 0
  | (u, b) :: rest => if veq v u then b else lookupDir v rest

lemma lookupDir_of_mem_of_nodup {v : V2} {b : Fin 3} :
    ∀ {ps : List (V2 × Fin 3)}, (ps.map Prod.fst).Nodup → (v, b) ∈ ps → lookupDir v ps = b
  | [], _, hmem => by cases hmem
  | (u, b') :: rest, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · cases hhead
      simp [lookupDir, veq_self]
    · have hvu : v ≠ u := by
        intro hEq
        subst hEq
        exact hnd.1 (List.mem_map.mpr ⟨(v, b), htail, rfl⟩)
      simp [lookupDir, veq_eq_false_of_ne hvu, lookupDir_of_mem_of_nodup hnd.2 htail]

def dirAt (c : Fin 3) (w : Walk7) (v : V2) : Fin 3 :=
  lookupDir v (walkTrace c w).1

def faceF0 : List V2 :=
  [mkV 0 0 0, mkV 0 0 1, mkV 0 1 0, mkV 0 1 1]

def distinct3 (a b c : Fin 3) : Bool :=
  (a != b) && (a != c) && (b != c)

def compatibleOnF0 (w₀ w₁ w₂ : Walk7) : Bool :=
  faceF0.all fun v => distinct3 (dirAt 0 w₀ v) (dirAt 1 w₁ v) (dirAt 2 w₂ v)

def bools : List Bool := [false, true]

def allWalks7 : List Walk7 :=
  bools.flatMap fun b1 =>
  bools.flatMap fun b2 =>
  bools.flatMap fun b3 =>
  bools.flatMap fun b4 =>
  bools.flatMap fun b5 =>
  bools.flatMap fun b6 =>
  bools.map fun b7 => (b1, b2, b3, b4, b5, b6, b7)

lemma mem_allWalks7 (w : Walk7) : w ∈ allWalks7 := by
  rcases w with ⟨b1, b2, b3, b4, b5, b6, b7⟩
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
    decide

def validWalks (c : Fin 3) : List Walk7 :=
  allWalks7.filter (isValidWalk c)

lemma mem_validWalks_iff {c : Fin 3} {w : Walk7} :
    w ∈ validWalks c ↔ isValidWalk c w = true := by
  simp [validWalks, mem_allWalks7 w]

/-- Pure Lean 4 kernel decision check (`0` `native_decide` / `0` `Lean.ofReduceBool`):
among the `4 × 4 × 4 = 64` triples of valid Hamiltonian cycles `(w₀, w₁, w₂)` starting along
directions `(0, 1, 2)` from `(0, 0, 0)`, none assigns pairwise-distinct outgoing directions to all
four vertices of the square face `F₀ = {v | v 0 = 0}`. -/
lemma no_valid_triple :
    ((validWalks 0).all fun w₀ =>
     (validWalks 1).all fun w₁ =>
     (validWalks 2).all fun w₂ =>
       !(compatibleOnF0 w₀ w₁ w₂)) = true := by
  decide

/-! ## 3. Extracting a Valid `Walk7` From Any Directed Hamiltonian Cycle -/

noncomputable def cycleDir {σ : Equiv.Perm V2} (hadj : ∀ v, cubeAdj v (σ v)) (v : V2) : Fin 3 :=
  Classical.choose (hadj v)

lemma bumpAt_cycleDir {σ : Equiv.Perm V2} (hadj : ∀ v, cubeAdj v (σ v)) (v : V2) :
    bumpAt (cycleDir hadj v) v = σ v :=
  Classical.choose_spec (hadj v)

lemma cycleDir_eq_of_eq {σ : Equiv.Perm V2} (hadj : ∀ v, cubeAdj v (σ v)) {v : V2} {b : Fin 3}
    (h : σ v = bumpAt b v) : cycleDir hadj v = b :=
  bumpAt_two_injective v ((bumpAt_cycleDir hadj v).trans h)

lemma cycle_extract_walk7 (c : Fin 3) {σ : Equiv.Perm V2}
    (hham : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ)
    (hstart : σ vZero = bumpAt c vZero) :
    ∃ w : Walk7, w ∈ validWalks c ∧ ∀ v : V2, dirAt c w v = cycleDir hham.1 v := by
  rcases hham with ⟨hadj, hcyc, hsupp⟩
  let u : ℕ → V2 := fun k => (σ ^ k) vZero
  let d : ℕ → Fin 3 := fun k => cycleDir hadj (u k)
  have hu_step : ∀ k : ℕ, bumpAt (d k) (u k) = u (k + 1) := by
    intro k
    dsimp [u, d]
    rw [bumpAt_cycleDir, pow_succ', Equiv.Perm.mul_apply]
  have hd0 : d 0 = c := cycleDir_eq_of_eq hadj (by simpa [u] using hstart)
  have hd_ne : ∀ k : ℕ, d (k + 1) ≠ d k := by
    intro k hEq
    have h2 : σ (σ (u k)) = u k := by
      calc
        σ (σ (u k)) = bumpAt (cycleDir hadj (σ (u k))) (bumpAt (d k) (u k)) := by
          rw [bumpAt_cycleDir, bumpAt_cycleDir]
        _ = bumpAt (d (k + 1)) (bumpAt (d k) (u k)) := by
          have : σ (u k) = u (k + 1) := by
            dsimp [u]; rw [pow_succ', Equiv.Perm.mul_apply]
          rw [this]
        _ = u k := by rw [hEq, bumpAt_two_involutive]
    exact perm_two_ne_self hcyc hsupp (u k) h2
  obtain ⟨b1, hb1⟩ := exists_bit_nextDir (hd_ne 0)
  obtain ⟨b2, hb2⟩ := exists_bit_nextDir (hd_ne 1)
  obtain ⟨b3, hb3⟩ := exists_bit_nextDir (hd_ne 2)
  obtain ⟨b4, hb4⟩ := exists_bit_nextDir (hd_ne 3)
  obtain ⟨b5, hb5⟩ := exists_bit_nextDir (hd_ne 4)
  obtain ⟨b6, hb6⟩ := exists_bit_nextDir (hd_ne 5)
  obtain ⟨b7, hb7⟩ := exists_bit_nextDir (hd_ne 6)
  let w : Walk7 := (b1, b2, b3, b4, b5, b6, b7)
  have htr : walkTrace c w =
      ([(u 0, d 0), (u 1, d 1), (u 2, d 2), (u 3, d 3),
        (u 4, d 4), (u 5, d 5), (u 6, d 6), (u 7, d 7)], u 8) := by
    dsimp [walkTrace, w, tracePairsAux]
    rw [hd0] at hb1
    have hc0 : bumpAt c vZero = u 1 := by rw [← hd0]; exact hu_step 0
    rw [hb1, hc0]
    rw [hb2, hu_step 1]
    rw [hb3, hu_step 2]
    rw [hb4, hu_step 3]
    rw [hb5, hu_step 4]
    rw [hb6, hu_step 5]
    rw [hb7, hu_step 6]
    rw [hu_step 7, ← hd0]
    rfl
  have hnodup : ([u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7] : List V2).Nodup := by
    have hinj := perm_orbit_injective hcyc hsupp vZero
    have hmap : ([u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7] : List V2) =
        ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map (fun i : Fin 8 => (σ ^ (i : ℕ)) vZero) := rfl
    rw [hmap]
    exact List.Nodup.map hinj (by decide)
  have hu8 : u 8 = vZero := perm_pow_eight hcyc hsupp vZero
  have hvalid : w ∈ validWalks c := by
    rw [mem_validWalks_iff]
    unfold isValidWalk
    rw [htr]
    dsimp
    rw [hu8, veq_self, Bool.true_and]
    exact nodupB_of_nodup hnodup
  refine ⟨w, hvalid, fun v => ?_⟩
  obtain ⟨i, rfl⟩ := (perm_orbit_bijective hcyc hsupp vZero).2 v
  change lookupDir (u (i : ℕ)) (walkTrace c w).1 = d (i : ℕ)
  rw [htr]
  dsimp only
  apply lookupDir_of_mem_of_nodup (by simpa using hnodup)
  fin_cases i <;> simp

/-! ## 4. Main Impossibility Theorem (`m = 2`) -/

theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  rintro ⟨σ, hcyc, hpart⟩
  have hex : ∀ c : Fin 3, ∃ idx : Fin 3, σ idx vZero = bumpAt c vZero :=
    fun c => (hpart vZero c).exists
  obtain ⟨i₀, hi₀⟩ := hex 0
  obtain ⟨i₁, hi₁⟩ := hex 1
  obtain ⟨i₂, hi₂⟩ := hex 2
  have hi01 : i₀ ≠ i₁ := by
    intro hEq
    have : bumpAt (m := 2) 0 vZero = bumpAt (m := 2) 1 vZero := by rw [← hi₀, hEq, hi₁]
    exact absurd (bumpAt_two_injective vZero this) (by decide)
  have hi02 : i₀ ≠ i₂ := by
    intro hEq
    have : bumpAt (m := 2) 0 vZero = bumpAt (m := 2) 2 vZero := by rw [← hi₀, hEq, hi₂]
    exact absurd (bumpAt_two_injective vZero this) (by decide)
  have hi12 : i₁ ≠ i₂ := by
    intro hEq
    have : bumpAt (m := 2) 1 vZero = bumpAt (m := 2) 2 vZero := by rw [← hi₁, hEq, hi₂]
    exact absurd (bumpAt_two_injective vZero this) (by decide)
  obtain ⟨w₀, hw₀, hdir₀⟩ := cycle_extract_walk7 0 (hcyc i₀) hi₀
  obtain ⟨w₁, hw₁, hdir₁⟩ := cycle_extract_walk7 1 (hcyc i₁) hi₁
  obtain ⟨w₂, hw₂, hdir₂⟩ := cycle_extract_walk7 2 (hcyc i₂) hi₂
  have hcomp : compatibleOnF0 w₀ w₁ w₂ = true := by
    rw [compatibleOnF0, List.all_eq_true]
    intro v _
    rw [hdir₀ v, hdir₁ v, hdir₂ v]
    unfold distinct3
    simp only [Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hEq
      exact hi01 ((hpart v (cycleDir (hcyc i₀).1 v)).unique
        (bumpAt_cycleDir (hcyc i₀).1 v).symm
        (hEq ▸ (bumpAt_cycleDir (hcyc i₁).1 v).symm))
    · intro hEq
      exact hi02 ((hpart v (cycleDir (hcyc i₀).1 v)).unique
        (bumpAt_cycleDir (hcyc i₀).1 v).symm
        (hEq ▸ (bumpAt_cycleDir (hcyc i₂).1 v).symm))
    · intro hEq
      exact hi12 ((hpart v (cycleDir (hcyc i₁).1 v)).unique
        (bumpAt_cycleDir (hcyc i₁).1 v).symm
        (hEq ▸ (bumpAt_cycleDir (hcyc i₂).1 v).symm))
  have hall0 := List.all_eq_true.mp no_valid_triple w₀ hw₀
  have hall1 := List.all_eq_true.mp hall0 w₁ hw₁
  have hall2 := List.all_eq_true.mp hall1 w₂ hw₂
  rw [hcomp] at hall2
  contradiction

end ClaudesCyclesM2
