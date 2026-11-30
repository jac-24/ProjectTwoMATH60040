/-
Copyright (c) 2026 Jibreel Chaudhry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jibreel Chaudhry
-/

module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.Radical
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
Project Two.
-/

@[expose] public section

def IsPiNumber (s : Set ℕ) (n : ℕ) : Prop :=
  ∀ {p : ℕ}, p.Prime → p ∣ n → p ∈ s

lemma in_pi_is_pi_num {s : Set ℕ} {p : ℕ} {a : ℕ} (hs : p ∈ s) (hp : p.Prime) :
    IsPiNumber s (p ^ a) := by
  intro n hn hnp
  rw [Nat.prime_eq_prime_of_dvd_pow hn hp hnp]
  exact hs

def IsPiPrimeNumber (s : Set ℕ) (n : ℕ) : Prop :=
  ∀ {p : ℕ}, p ∈ s → ¬ (p ∣ n)

def IsPiSubgroup {G : Type*} [Group G] (s : Set ℕ) (H : Subgroup G) : Prop :=
  IsPiNumber s (Nat.card H)

@[simp]
lemma pi_subgroup_pi_num {G : Type*} [Group G] (s : Set ℕ) (H : Subgroup G) :
    IsPiSubgroup s H ↔ IsPiNumber s (Nat.card H) := by rfl

def IsHallSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  (Nat.card H).Coprime (H.index)

structure IsHallPiSubgroup {G : Type*} [Group G] (s : Set ℕ) (H : Subgroup G) where
  pi_subgroup : IsPiSubgroup s H
  hall_subgroup : IsHallSubgroup H

lemma hall_pi_pi_num {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : IsPiNumber s (Nat.card H) := h.pi_subgroup

lemma hall_pi_coprime_index {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : (Nat.card H).Coprime (H.index) := h.hall_subgroup

structure IsNonTrivNormal {G : Type*} [Group G] (N : Subgroup G) where
  normal : N.Normal
  not_bot : N ≠ ⊥

@[simp]
lemma non_triv_norm_iff {G : Type*} [Group G] (N : Subgroup G) :
    IsNonTrivNormal N ↔ (N.Normal ∧ N ≠ ⊥) := by
  sorry

/-- In any nontrivial group `G` we have that `⊤ : Subgroup G` is a nontrivial normal
subgroup. -/
lemma top_non_triv_norm (G : Type*) [Nontrivial G] [Group G] :
    IsNonTrivNormal (⊤ : Subgroup G) := by simp

/-- In any finite nontrivial group `G` we have that there exists a minimal normal subgroup
of `G`. -/
theorem exists_min_norm_subgroup (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, Minimal (IsNonTrivNormal) N :=
  exists_minimal_of_wellFoundedLT IsNonTrivNormal (Exists.intro ⊤ (top_non_triv_norm G))

lemma min_norm_containment {G : Type*} [Group G] {N : Subgroup G} (hN : Minimal IsNonTrivNormal N)
    {K : Subgroup G} (hK : IsNonTrivNormal K) (hKN : K ≤ N) : K = N := by
  symm
  rw [minimal_iff] at hN
  exact hN.2 hK hKN

lemma is_min_norm_is_non_triv_norm {G : Type*} [Group G] (N : Subgroup G)
    (hN : Minimal IsNonTrivNormal N) : IsNonTrivNormal N := hN.1

lemma is_min_norm_norm {G : Type*} [Group G] (N : Subgroup G) (hN : Minimal IsNonTrivNormal N) :
    N.Normal := (is_min_norm_is_non_triv_norm N hN).normal

lemma is_min_norm_not_bot {G : Type*} [Group G] (N : Subgroup G)
    (hN : Minimal IsNonTrivNormal N) : N ≠ ⊥ := (is_min_norm_is_non_triv_norm N hN).not_bot

/-- If `m n : ℕ` are π-numbers then so is `m * n`. -/
lemma pi_num_clos_mul {s : Set ℕ} {m n : ℕ} (hm : IsPiNumber s m) (hn : IsPiNumber s n) :
    IsPiNumber s (m * n) := by
  intro p hp hmn
  rcases (hp.dvd_or_dvd hmn) with hpm | hpn
  · exact hm hp hpm
  · exact hn hp hpn

/-- `1 : ℕ` is a π-number for any non-empty set of primes `s`. -/
lemma one_is_pi_num {s : Set ℕ} : IsPiNumber s 1 := by
  intro p hp hp_one
  by_contra hs
  exact hp.not_dvd_one hp_one

lemma div_pi_num_is_pi_num {s : Set ℕ} {m n : ℕ} (hn : IsPiNumber s n) (hmn : m ∣ n) :
    IsPiNumber s m :=
  fun hp hpm ↦ hn hp (dvd_trans hpm hmn)

open scoped IsMulCommutative in
lemma mul_pow_is_one {G : Type*} [Group G] [IsMulCommutative G] {p : ℕ} {a b : G}
    (ha : a ^ p = 1) (hb : b ^ p = 1) : (a * b) ^ p = 1 := by
  rw [mul_pow, ha, hb, one_mul]

open scoped IsMulCommutative in
lemma inv_pow_is_one {G : Type*} [Group G] [IsMulCommutative G] {p : ℕ} {a : G}
    (ha : a ^ p = 1) : a⁻¹ ^ p = 1 := by
  rw [inv_pow, ha, inv_one]

-- Means don't have to worry about diamonds with Subgroup N and CommGroup N in later theorems
-- if don't open scoped IsMulCommutative
def PowSubgroup (p : ℕ) (G : Type*) [Group G] [IsMulCommutative G] : Subgroup G where
  carrier := {x | x ^ p = 1}
  one_mem' := by simp
  mul_mem' := fun ha hb ↦ mul_pow_is_one ha hb
  inv_mem' := fun ha ↦ inv_pow_is_one ha

-- Included another simp lemma and then removed it remember
@[simp]
lemma in_pow_subgroup {G : Type*} [Group G] [IsMulCommutative G] (p : ℕ) (x : G) :
    x ∈ PowSubgroup p G ↔ x ^ p = 1 := by
  rfl

/-- For a commutative group `G` and any `p : ℕ` we have that `PowSubgroup p G` is characteristic
in `G`. -/
instance pow_subgroup_is_char (G : Type*) [Group G] [IsMulCommutative G] (p : ℕ) :
    (PowSubgroup p G).Characteristic := by
  refine Subgroup.characteristic_iff_map_le.2 (fun f x ⟨y, hy, hyx⟩ ↦ ?_)
  simp only [SetLike.mem_coe, in_pow_subgroup] at hy ⊢
  rw [← hyx, ← map_pow, hy, map_one]

/-- In a solvable group we have that any minimal normal subgroup is abelian. -/
theorem min_norm_in_solv_is_comm {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hNbot : N ≠ ⊥) (hNmin : ∀ K : Subgroup G, K.Normal → K ≤ N
    → (K = ⊥) ∨ (K = N)) : IsMulCommutative N := by
  refine Subgroup.commutator_self_eq_bot_iff.1 ?_
  refine (hNmin ⁅N, N⁆ (Subgroup.commutator_normal N N)
    (Subgroup.commutator_le_self N)).resolve_right ?_
  refine ne_of_lt <| Group.IsSolvable.commutator_lt_of_ne_bot hNbot

/-- In a commutative group `G`, we have that if `p ∣ Nat.card G` then `PowSubgroup p G` is not
the trivial subgroup. -/
lemma pow_subgr_divisor_not_bot {G : Type*} [Finite G] [Group G] [IsMulCommutative G]
    {p : ℕ} (h : p ∣ Nat.card G) (hp : Nat.Prime p) : PowSubgroup p G ≠ ⊥ := by
  let : Fact p.Prime := ⟨hp⟩ -- Cauchy theorem uses instance of being prime
  rcases exists_prime_orderOf_dvd_card' p h with ⟨x, hx⟩
  rw [orderOf_eq_prime_iff] at hx
  simp only [ne_eq, (PowSubgroup p G).ne_bot_iff_exists_ne_one, Subtype.exists, Subgroup.mk_eq_one,
    in_pow_subgroup, exists_prop]
  refine Exists.intro x ⟨hx.1, hx.2⟩

lemma not_bot_normal_in_min_normal {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {H : Subgroup G} [hNorm : H.Normal] (hHbot : H ≠ ⊥) (hHN : H ≤ N) (_hNbot : N ≠ ⊥)
    (hNmin : ∀ {K : Subgroup G}, K.Normal → K ≤ N → (K = ⊥) ∨ (K = N)) : H = N :=
  (hNmin hNorm hHN).resolve_left hHbot

/-- In a finite group we have that any non-trivial subgroup has order greater than 1. -/
lemma non_triv_subgr_has_prime_div {G : Type*} [Group G] {H : Subgroup G} [Finite G] (h : H ≠ ⊥) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ Nat.card H := by
  apply Nat.ne_one_iff_exists_prime_dvd.1
  simp only [ne_eq, Subgroup.card_eq_one]
  exact h

open scoped IsMulCommutative in
/-- For a finite group `G`, `N` a subgroup of `G`, and any `p : ℕ` we have that
`PowSubgroup p N` is normal in `G`. -/
lemma pow_subgroup_normal_in_larger_group {G : Type*} [Group G] [Finite G] (p : ℕ)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    ((PowSubgroup p N).map N.subtype).Normal :=
  ConjAct.normal_of_characteristic_of_normal

/-- A non-trivial subgroup of a subgroup is non-trivial in the larger group. -/
lemma subgroup_not_bot_subtype_not_bot {G : Type*} [Group G] {H : Subgroup G} {K : Subgroup H}
    (h : K ≠ ⊥) : K.map H.subtype ≠ ⊥ := by
  simpa [(K.map_eq_bot_iff_of_injective (H.subtype_injective)).not]

lemma pow_subgroup_is_whole_subgroup {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] [IsMulCommutative N] {p : ℕ} (_hNbot : N ≠ ⊥) (hNmin : ∀ K : Subgroup G,
    K.Normal → K ≤ N → (K = ⊥) ∨ (K = N)) (hpdiv : p ∣ Nat.card N) (hpprime : p.Prime) :
    (PowSubgroup p N).map N.subtype = N := by
  apply (hNmin ((PowSubgroup p N).map N.subtype) (pow_subgroup_normal_in_larger_group p N)
    (Subgroup.map_subtype_le (PowSubgroup p N))).resolve_left
  exact (subgroup_not_bot_subtype_not_bot (pow_subgr_divisor_not_bot hpdiv hpprime))

lemma pow_subgroup_whole_group_order {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] [IsMulCommutative N] {p : ℕ} (hNbot : N ≠ ⊥) (hNmin : ∀ K : Subgroup G,
    K.Normal → K ≤ N → (K = ⊥) ∨ (K = N)) (hpdiv : p ∣ Nat.card N) (hpprime : p.Prime)
    {x : N} : x ^ p = 1 := by
  -- Coerced type contains element of type G and the fact that
  -- this element is contained in N
  rcases x with ⟨a, ha⟩
  -- x ∈ N means that it is in PowSubgroup p N as these are equal (coerced)
  rw [← (pow_subgroup_is_whole_subgroup hNbot hNmin hpdiv hpprime)] at ha
  simp only [Subgroup.mem_map, in_pow_subgroup, Subgroup.subtype_apply, Subtype.exists,
    SubmonoidClass.mk_pow, Subgroup.mk_eq_one, exists_and_left, exists_prop,
    exists_eq_right_right] at ha ⊢
  exact ha.1

/-- Given a solvable group `G` and a minimal normal subgroup `N` we have that `N` is a
p-group for some prime `p`. -/
theorem elementary_abelian {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hNbot : N ≠ ⊥) (hNmin : ∀ K : Subgroup G,
    K.Normal → K ≤ N → (K = ⊥) ∨ (K = N)) : ∃ p : ℕ, p.Prime ∧ IsPGroup p N := by
  let : IsMulCommutative N := min_norm_in_solv_is_comm hNbot hNmin
  rcases non_triv_subgr_has_prime_div hNbot with ⟨p, hpprime, hpdiv⟩
  refine Exists.intro p ⟨hpprime, fun x ↦ Exists.intro 1 ?_⟩
  rw [pow_one]
  exact pow_subgroup_whole_group_order hNbot hNmin hpdiv hpprime

/-- Given a solvable group `G` and a minimal normal subgroup `N` we have that `N` has
prime power order. -/
-- hNbot : N ≠ ⊥ gives use [Nontrivial G]?
lemma prime_power_order {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hNbot : N ≠ ⊥) (hNmin : ∀ K : Subgroup G, -- n ≥ 1 ?
    K.Normal → K ≤ N → (K = ⊥) ∨ (K = N)) : ∃ p, p.Prime ∧ (∃ n : ℕ, (Nat.card N) = p ^ n) := by
  rcases elementary_abelian hNbot hNmin with ⟨p, hpprime, hpgr⟩
  refine Exists.intro p ⟨hpprime, ?_⟩
  let : Fact p.Prime := ⟨hpprime⟩
  rw [IsPGroup.iff_card] at hpgr
  exact hpgr

lemma prime_power_order' {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hNbot : N ≠ ⊥) (hNmin : ∀ K : Subgroup G, -- n ≥ 1 ?
    K.Normal → K ≤ N → (K = ⊥) ∨ (K = N)) : ∃ p, p.Prime ∧ (∃ n : ℕ, 0 < n ∧ (Nat.card N) = p ^ n)
    := by
  rcases prime_power_order hNbot hNmin with ⟨p, hpprime, ⟨a, ha⟩⟩
  refine Exists.intro p ⟨hpprime, Exists.intro a ⟨?_, ha⟩⟩
  by_contra h
  simp only [not_lt, nonpos_iff_eq_zero] at h
  rw [h] at ha
  simp only [pow_zero, Subgroup.card_eq_one] at ha
  apply hNbot
  exact ha

theorem hall_existence (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] (s : Set ℕ) :
    ∃ H : Subgroup G, IsHallPiSubgroup s H := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n hind =>
    by_cases h : 1 < n
    · rw [← hcard] at h
      let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 h
      rcases exists_min_norm_subgroup G with ⟨N, hN⟩
      let : N.Normal := is_min_norm_norm N hN
      rcases prime_power_order' (is_min_norm_not_bot N hN) ?_ with ⟨p, hpprime, ⟨a, ha1, ha2⟩⟩
      have : Nat.card (G ⧸ N) < n := by
        rw [← hcard, N.card_eq_card_quotient_mul_card_subgroup, ha2]
        simp only [Nat.card_pos, lt_mul_iff_one_lt_right]
        refine Nat.one_lt_pow ?_ ?_
        · rw [a.ne_zero_iff_zero_lt]
          exact ha1
        · exact hpprime.one_lt
      have what : ∃ H : Subgroup (G ⧸ N), IsHallPiSubgroup s H := by
        apply hind
        · exact this
        · rfl
      rcases what with ⟨M, hM⟩
      let H := M.comap (QuotientGroup.mk' N)
      have hmm : N ≤ H := by
        exact QuotientGroup.le_comap_mk' N M
      by_cases hs : p ∈ s
      · use H
        constructor
        · simp only [pi_subgroup_pi_num]
          have hmm : Nat.card H = (Nat.card M) * (Nat.card N) := by sorry
          rw [hmm]
          apply pi_num_clos_mul
          · sorry
        · sorry
      · sorry
    · sorry

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
#check G ⧸ N
