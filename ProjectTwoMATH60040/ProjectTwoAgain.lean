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
# Project Two

In this file I prove Hall's existence theorem which states that every finite solvable group
contains a Hall π-subgroup.

## Main definitions

- `IsPiSubgroup` : This is a subgroup which has order a π-number.
- `IsHallPiSubgroup` : This is a subgroup which is a π-subgroup and whose index
is a π'-number.
- `Subgroup.minNorm` : This is a nontrivial normal subgroup which is minimal with respect
to inclusion of subgroups.

## Main results

- `prime_power_order` : ...
- `hall_existence` : Given `G` a finite solvable group and `s : Set ℕ` we have that there exists
a Hall π-subgroup of `G`.

## References
- [I. Martin Isaacs. Finite Group Theory, volume 92 of Graduate Studies in Mathematics. American
Mathematical Society.]

-/

@[expose] public section

/-- Given `s : Set ℕ`, we say `n : ℕ` is a π-number if it is divisible only by
primes in `s`. -/
def IsPiNumber (s : Set ℕ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ s

/-- If a prime divides a π-number then it must be in π. -/
lemma prime_div_pi_num {s : Set ℕ} {p n : ℕ} (hp : p.Prime) (hn : IsPiNumber s n)
    (hnp : p ∣ n) : p ∈ s := hn p hp hnp

lemma in_pi_is_pi_num {s : Set ℕ} {p : ℕ} {a : ℕ} (hs : p ∈ s) (hp : p.Prime) :
    IsPiNumber s (p ^ a) := by
  intro n hn hnp
  rw [Nat.prime_eq_prime_of_dvd_pow hn hp hnp]
  exact hs

/-- If `m n : ℕ` are π-numbers then so is `m * n`. -/
lemma IsPiNumber.pi_num_clos_mul {s : Set ℕ} {m n : ℕ} (hm : IsPiNumber s m) (hn : IsPiNumber s n) :
    IsPiNumber s (m * n) := by
  intro p hp hmn
  rcases (hp.dvd_or_dvd hmn) with hpm | hpn
  · exact hm p hp hpm
  · exact hn p hp hpn

/-- `1 : ℕ` is a π-number for any non-empty set of primes `s`. -/
lemma one_is_pi_num {s : Set ℕ} : IsPiNumber s 1 := by
  intro p hp hp_one
  by_contra hs
  exact hp.not_dvd_one hp_one

lemma div_pi_num_is_pi_num {s : Set ℕ} {m n : ℕ} (hn : IsPiNumber s n) (hmn : m ∣ n) :
    IsPiNumber s m :=
  fun p hp hpm ↦ hn p hp (dvd_trans hpm hmn)

lemma IsPiNumber.pi_num_pi_prime_num_coprime {m n : ℕ} {s : Set ℕ} (hm : IsPiNumber s m)
    (hn : IsPiNumber sᶜ n) : m.Coprime n := by
  by_contra h
  rw [Nat.Prime.not_coprime_iff_dvd] at h
  rcases h with ⟨p, hpprime, hpm, hpn⟩
  apply (Set.mem_compl_iff s p).mp (prime_div_pi_num hpprime hn hpn)
  exact prime_div_pi_num hpprime hm hpm

lemma IsPiNumber.pi_num_pi_prime_num_coprime' {m n : ℕ} {s : Set ℕ} (hm : IsPiNumber sᶜ m)
    (hn : IsPiNumber s n) : m.Coprime n :=
  Nat.Coprime.symm (hn.pi_num_pi_prime_num_coprime hm)

/-- Given `G` a group and `s : Set ℕ`, a π-subgroup is a subgroup of `G` such that its
order is a π-number (with respect to the set `s`). -/
def IsPiSubgroup {G : Type*} [Group G] (s : Set ℕ) (H : Subgroup G) : Prop :=
  IsPiNumber s (Nat.card H)

@[simp]
lemma pi_subgroup_pi_num {G : Type*} [Group G] (s : Set ℕ) (H : Subgroup G) :
    IsPiSubgroup s H ↔ IsPiNumber s (Nat.card H) := by rfl

/-- Given `G` a group, a Hall subgroup is a subgroup of `G` such that its order
and index in `G` are coprime. -/
def IsHallSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  (Nat.card H).Coprime (H.index)

@[simp]
lemma hall_subgroup_coprime_index {G : Type*} [Group G] (H : Subgroup G) :
  IsHallSubgroup H ↔ (Nat.card H).Coprime (H.index) := by rfl

/-- Given `G` a group and `s : Set ℕ`, a Hall π-subgroup is a π-subgroup of `G` such that
its index in `G` is a π'-number (with respect to the set `s`). -/
structure IsHallPiSubgroup {G : Type*} [Group G] (s : Set ℕ) (H : Subgroup G) where
  pi_subgroup : IsPiSubgroup s H
  hall_subgroup : IsPiNumber sᶜ (H.index)

lemma hall_pi_prime_index {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : IsPiNumber sᶜ (H.index) := h.hall_subgroup

/-- Any Hall π-subgroup is a π-subgroup. -/
lemma hall_pi_subgroup_pi_subgroup {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : IsPiSubgroup s H := h.pi_subgroup

/-- Any Hall π-subgroup is a Hall subgroup. -/
lemma hall_pi_subgroup_hall_subgroup {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : IsHallSubgroup H :=
  (hall_pi_subgroup_pi_subgroup h).pi_num_pi_prime_num_coprime (hall_pi_prime_index h)

-- class IsNonTrivNormal {G : Type*} [Group G] (N : Subgroup G) : Prop where
  -- hnorm : N.Normal
  -- hnebot : N ≠ ⊥

/-- Given a group `G` we say that `N : Subgroup G` is a minimal normal subgroup
if it is nontrivial and normal. -/
def Subgroup.minNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  Minimal (fun H ↦ H.Normal ∧ H ≠ ⊥) N

-- instance [IsNonTrivNormal N] : N.Normal := by

lemma Subgroup.minNormal.is_min_norm_is_non_triv_norm {G : Type*} [Group G] {N : Subgroup G}
    (hN : N.minNormal) : N.Normal ∧ N ≠ ⊥ := hN.1

lemma Subgroup.minNormal.is_min_norm_norm {G : Type*} [Group G] {N : Subgroup G}
    (hN : N.minNormal) : N.Normal := (hN.is_min_norm_is_non_triv_norm).1

lemma Subgroup.minNormal.is_min_norm_not_bot {G : Type*} [Group G] {N : Subgroup G}
    (hN : N.minNormal) : N ≠ ⊥ := (hN.is_min_norm_is_non_triv_norm).2

/-- In any finite nontrivial group `G` we have that there exists a minimal normal subgroup
of `G`. -/
theorem exists_min_norm_subgroup (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.minNormal := by
  apply exists_minimal_of_wellFoundedLT
  exact Exists.intro ⊤ ⟨Subgroup.normal_top, top_ne_bot⟩

/-- Given a group `G` and a minimal normal subgroup `N : Subgroup G` we have that
for any `K : Subgroup G` normal in `G` and contained in `N`, either `K = ⊥` or
`K = N`. -/
lemma Subgroup.minNormal.in_min_norm_bot_or_equal {G : Type*} [Group G] {N : Subgroup G}
    (hN : N.minNormal) {K : Subgroup G} [hK : K.Normal] (hKN : K ≤ N) :
    K = ⊥ ∨ K = N := by
  by_cases h : K = ⊥
  · refine Or.inl h
  · refine Or.inr (le_antisymm hKN (hN.2 ⟨hK, h⟩ hKN))

lemma Subgroup.minNormal.in_min_norm_not_bot {G : Type*} [Group G] {N : Subgroup G}
    (hN : N.minNormal) {K : Subgroup G} [K.Normal] (hK : K ≠ ⊥) (hKN : K ≤ N) : K = N :=
  (hN.in_min_norm_bot_or_equal hKN).resolve_left hK

lemma Subgroup.minNormal.in_min_norm_eq_bot {G : Type*} [Group G] {N : Subgroup G}
    (hN : N.minNormal) {K : Subgroup G} [K.Normal] (hK : K ≠ N) (hKN : K ≤ N) : K = ⊥ :=
  (hN.in_min_norm_bot_or_equal hKN).resolve_right hK

open scoped IsMulCommutative in
lemma mul_pow_is_one {G : Type*} [Group G] [IsMulCommutative G] {p : ℕ} {a b : G}
    (ha : a ^ p = 1) (hb : b ^ p = 1) : (a * b) ^ p = 1 := by
  rw [mul_pow, ha, hb, one_mul]

open scoped IsMulCommutative in
lemma inv_pow_is_one {G : Type*} [Group G] [IsMulCommutative G] {p : ℕ} {a : G}
    (ha : a ^ p = 1) : a⁻¹ ^ p = 1 := by
  rw [inv_pow, ha, inv_one]

/-- Given a commutative group `G` and `p : ℕ` a prime, we define `PowSubgroup p G`
to be the subgroup consisting of all the elements of `G` that have order `p` along with
the identity element. -/
def PowSubgroup (p : ℕ) (G : Type*) [Group G] [IsMulCommutative G] : Subgroup G where
  carrier := {x | x ^ p = 1}
  one_mem' := by simp
  mul_mem' := fun ha hb ↦ mul_pow_is_one ha hb
  inv_mem' := fun ha ↦ inv_pow_is_one ha

@[simp]
lemma in_pow_subgroup {G : Type*} [Group G] [IsMulCommutative G] (p : ℕ) (x : G) :
    x ∈ PowSubgroup p G ↔ x ^ p = 1 := by
  rfl

lemma pow_subgroup_order_prime (G : Type*) [Group G] [Finite G] [IsMulCommutative G] {p : ℕ}
    (hpprime : p.Prime) : ∃ n : ℕ, Nat.card (PowSubgroup p G) = p ^ n := by
  let : Fact p.Prime := ⟨hpprime⟩
  refine IsPGroup.iff_card.mp (fun x ↦ Exists.intro 1 ?_)
  rw [pow_one]
  rcases x with ⟨a, ha⟩
  simp only [SubmonoidClass.mk_pow, Subgroup.mk_eq_one]
  exact ha

/-- For a commutative group `G` and any `p : ℕ` we have that `PowSubgroup p G` is characteristic
in `G`. -/
instance pow_subgroup_is_char (G : Type*) [Group G] [IsMulCommutative G] (p : ℕ) :
    (PowSubgroup p G).Characteristic := by
  refine Subgroup.characteristic_iff_map_le.2 (fun f x ⟨y, hy, hyx⟩ ↦ ?_)
  simp only [SetLike.mem_coe, in_pow_subgroup] at hy ⊢
  rw [← hyx, ← map_pow, hy, map_one]

/-- Given a solvable group `G` and `N : Subgroup G` a minimal normal subgroup of `G` we
have that `N` is commutative. -/
theorem min_norm_in_solv_is_comm {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hN : N.minNormal) : IsMulCommutative N := by
  refine Subgroup.commutator_self_eq_bot_iff.1 (hN.in_min_norm_eq_bot ?_ N.commutator_le_self)
  exact ne_of_lt (Group.IsSolvable.commutator_lt_of_ne_bot (hN.is_min_norm_not_bot))

/-- In a commutative group `G`, we have that if `p ∣ Nat.card G`, where `p : ℕ` is some prime,
then `PowSubgroup p G` is not the trivial subgroup. -/
lemma pow_subgroup_divisor_not_bot {G : Type*} [Finite G] [Group G] [IsMulCommutative G]
    {p : ℕ} (h : p ∣ Nat.card G) (hp : Nat.Prime p) : PowSubgroup p G ≠ ⊥ := by
  let : Fact p.Prime := ⟨hp⟩ -- Cauchy theorem uses instance of being prime
  rcases exists_prime_orderOf_dvd_card' p h with ⟨x, hx⟩
  rw [orderOf_eq_prime_iff] at hx
  simp only [ne_eq, (PowSubgroup p G).ne_bot_iff_exists_ne_one, Subtype.exists, Subgroup.mk_eq_one,
    in_pow_subgroup, exists_prop]
  refine Exists.intro x ⟨hx.1, hx.2⟩

/-- In a finite group `G` we have that for any nontrivial subgroup `H`, there exists some `p : ℕ`
prime such that `p ∣ Nat.card H`. -/
lemma non_triv_subgroup_has_prime_div {G : Type*} [Group G] {H : Subgroup G} [Finite G]
    (h : H ≠ ⊥) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ Nat.card H := by
  apply Nat.ne_one_iff_exists_prime_dvd.1
  simp only [ne_eq, Subgroup.card_eq_one]
  exact h

open scoped IsMulCommutative in
/-- For a finite group `G`, `N` a subgroup of `G`, and any `p : ℕ` we have that
`PowSubgroup p N` is normal in `G`. -/
instance pow_subgroup_normal_in_larger_group {G : Type*} [Group G] [Finite G] (p : ℕ)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    ((PowSubgroup p N).map N.subtype).Normal :=
  ConjAct.normal_of_characteristic_of_normal

/-- For a group `G` and a subgroup `H : Subgroup G` we have that for any nontrivial subgroup
of `H`, the corresponding subgroup in `G` is nontrivial. -/
lemma subgroup_not_bot_subtype_not_bot {G : Type*} [Group G] {H : Subgroup G} {K : Subgroup H}
    (h : K ≠ ⊥) : K.map H.subtype ≠ ⊥ := by
  simpa [(K.map_eq_bot_iff_of_injective (H.subtype_injective)).not]

@[simp]
lemma pow_subgroup_is_whole_subgroup {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [Group.IsSolvable G] [IsMulCommutative N] {p : ℕ} (hN : N.minNormal)
    (hpdiv : p ∣ Nat.card N) (hpprime : p.Prime) : (PowSubgroup p N).map N.subtype = N := by
  let : N.Normal := hN.is_min_norm_norm
  exact hN.in_min_norm_not_bot (subgroup_not_bot_subtype_not_bot
    (pow_subgroup_divisor_not_bot hpdiv hpprime)) (N.map_subtype_le (PowSubgroup p N))

-- Don't need this but think about if want to keep it.
lemma pow_subgroup_whole_group_order {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] [IsMulCommutative N] {p : ℕ} (hN : N.minNormal)
    (hpdiv : p ∣ Nat.card N) (hpprime : p.Prime) {x : N} : x ^ p = 1 := by
  rcases x with ⟨a, ha⟩
  rw [← pow_subgroup_is_whole_subgroup hN hpdiv hpprime] at ha
  simp only [Subgroup.mem_map, in_pow_subgroup, Subgroup.subtype_apply, Subtype.exists,
    SubmonoidClass.mk_pow, Subgroup.mk_eq_one, exists_and_left, exists_prop,
    exists_eq_right_right] at ha ⊢
  exact ha.1

/-- Given a solvable group `G` and a minimal normal subgroup `N` we have that `N` has
prime power order. -/
theorem prime_power_order {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hN : N.minNormal) :
    ∃ p n : ℕ, p.Prime ∧ Nat.card N = p ^ n := by
  let : IsMulCommutative N := min_norm_in_solv_is_comm hN
  rcases non_triv_subgroup_has_prime_div (hN.is_min_norm_not_bot) with ⟨p, hpprime, hpdiv⟩
  rcases pow_subgroup_order_prime N hpprime with ⟨n, hn⟩
  refine Exists.intro p (Exists.intro n ⟨hpprime, ?_⟩)
  simp only [← hn, ← pow_subgroup_is_whole_subgroup hN hpdiv hpprime]
  exact Subgroup.card_subtype N (PowSubgroup p ↥N)

--
lemma prime_power_order' {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hN : N.minNormal) :
    ∃ p n : ℕ, p.Prime ∧  0 < n ∧ Nat.card N = p ^ n := by
  rcases prime_power_order hN with ⟨p, n, ⟨hpprime, hpN⟩⟩
  refine Exists.intro p (Exists.intro n ⟨hpprime, ⟨?_, hpN⟩⟩)
  sorry -- Easy to do, want clean way

/-- Given `G` a finite solvable group and `N` a normal subgroup in `G` whose order
and index are coprime we have that there exists `K` a subgroup of `G` such that
the order of `K` is equal to the order of the quotient group `G ⧸ N`. -/
lemma schur_zassenhaus {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] (hN : (Nat.card N).Coprime N.index) :
    ∃ K : Subgroup G, (Nat.card K) = Nat.card (G ⧸ N) := by
  rcases N.exists_left_complement'_of_coprime hN with ⟨K, hK⟩
  refine Exists.intro K ?_
  rw [← mul_right_cancel_iff_of_pos ?_, Subgroup.IsComplement'.card_mul_card hK,
    Subgroup.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.card_pos

lemma step1' {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [N.Normal] (M : Subgroup (G ⧸ N)) :
    (Nat.card M) * (Nat.card N) = Nat.card (M.comap (QuotientGroup.mk' N)) := by
  simp only [← (QuotientGroup.ker_mk' N)]
  sorry

lemma step1'' {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [N.Normal] (M : Subgroup (G ⧸ N)) :
    Nat.card (M.comap (QuotientGroup.mk' N)) =
    (Subgroup.relIndex (N) (M.comap (QuotientGroup.mk' N))) * Nat.card N := by
  simp only [← QuotientGroup.ker_mk' N]
  rw [Subgroup.relIndex_ker]
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
  sorry

lemma step2' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N H : Subgroup G}
    (hNH : N ≤ H) : Nat.card (N.subgroupOf H) = Nat.card N := by
  apply Nat.card_congr -- Bijection between two types means that they have same cardinality
  apply MulEquiv.toEquiv
  exact Subgroup.subgroupOfEquivOfLe hNH

lemma step3' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] (M : Subgroup (G ⧸ N)) :
    (N.subgroupOf (M.comap (QuotientGroup.mk' N))).index = Nat.card M := by
  simp only [← (QuotientGroup.ker_mk' N)]
  rw [← Subgroup.relIndex, Subgroup.relIndex_ker,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]

lemma step4' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiNumber sᶜ (Nat.card N)) :
    (Nat.card (N.subgroupOf (M.comap (QuotientGroup.mk' N)))).Coprime
    ((N.subgroupOf (M.comap (QuotientGroup.mk' N))).index) := by
  rw [step2' (QuotientGroup.le_comap_mk' N M), step3']
  apply hN.pi_num_pi_prime_num_coprime' (hall_pi_subgroup_pi_subgroup hM)

/-- Get existence of the K : Subgroup H such that |K| = |H ⧸ N.subgroupOf H|. -/
lemma step5' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiNumber sᶜ (Nat.card N)) : ∃ K : Subgroup (M.comap (QuotientGroup.mk' N)),
    Nat.card K = Nat.card (((M.comap (QuotientGroup.mk' N))) ⧸
    (N.subgroupOf ((M.comap (QuotientGroup.mk' N))))) := by
  rcases schur_zassenhaus (step4' hM hN) with ⟨K, hK⟩
  use K

lemma step6' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G} [N.Normal]
    {M : Subgroup (G ⧸ N)} (_K : Subgroup (M.comap (QuotientGroup.mk' N))) :
    Nat.card ((Subgroup.comap (QuotientGroup.mk' N) M) ⧸
    N.subgroupOf (Subgroup.comap (QuotientGroup.mk' N) M)) = Nat.card M := by
  rw [← Subgroup.index, ← Subgroup.relIndex]
  simp only [← (QuotientGroup.ker_mk' N)]
  rw [Subgroup.relIndex_ker]
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]

lemma step7' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiNumber sᶜ (Nat.card N)) : ∃ K : Subgroup (M.comap (QuotientGroup.mk' N)),
    Nat.card K = Nat.card M := by
  rcases step5' hM hN with ⟨K, hK⟩
  rw [step6' K] at hK
  use K

lemma step8' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiNumber sᶜ (Nat.card N)) : ∃ K : Subgroup G, (Nat.card K = Nat.card M)
    ∧ (K ≤ M.comap (QuotientGroup.mk' N)) := by
  rcases step7' hM hN with ⟨K, hK⟩
  use K.map ((M.comap (QuotientGroup.mk' N)).subtype)
  rw [Subgroup.card_subtype]
  refine ⟨hK, Subgroup.map_subtype_le K⟩

lemma step9' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hpprime : p.Prime) (hN : Nat.card N = p ^ a) (hs : p ∉ s) :
    ∃ K : Subgroup G, (Nat.card K = Nat.card M) ∧ (K ≤ (M.comap (QuotientGroup.mk' N))) := by
  have : IsPiNumber sᶜ (Nat.card N) := by
    rw [hN]
    exact in_pi_is_pi_num hs hpprime
  rcases step8' hM this with ⟨K, hK⟩
  use K

lemma step10' {G : Type*} [Group G] [Finite G] {N K : Subgroup G}
    [N.Normal] {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hN : Nat.card N = p ^ a)
    (hK : Nat.card K = Nat.card M) (hM : IsHallPiSubgroup s M) (hp : p ∉ s)
    (hpprime : p.Prime) (hKH : K ≤ (M.comap (QuotientGroup.mk' N))) :
    K.index = (Nat.card N) * (M.comap (QuotientGroup.mk' N)).index := by
  rw [← Subgroup.relIndex_mul_index hKH]
  simp only [mul_eq_mul_right_iff]
  left
  sorry

/-- Given a finite group `G` and a nontrivial normal subgroup `N` we have that the order
of `G ⧸ N` is strictly less than the order of `G`. -/
lemma order_quotient_lt_order_group {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [N.Normal] (hN : 1 < Nat.card N) : Nat.card (G ⧸ N) < Nat.card G := by
  rw [N.card_eq_card_quotient_mul_card_subgroup]
  simpa

lemma order_quotient_lt_order_group_prime {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [N.Normal] {p a : ℕ} (hpprime : p.Prime) (ha : 0 < a) (hN : Nat.card N = p ^ a) :
    Nat.card (G ⧸ N) < Nat.card G := by
  apply order_quotient_lt_order_group
  rw [hN]
  exact Nat.one_lt_pow ((a.ne_zero_iff_zero_lt).2 ha) hpprime.one_lt

lemma induction_pi_subgroup_p_in_s {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hN : Nat.card N = p ^ a)
    (hM : IsHallPiSubgroup s M) (hp : p ∈ s) (hpprime : p.Prime) :
    IsPiSubgroup s (M.comap (QuotientGroup.mk' N)) := by
  rw [pi_subgroup_pi_num, ← (step1' M), hN]
  exact (hall_pi_subgroup_pi_subgroup hM).pi_num_clos_mul (in_pi_is_pi_num hp hpprime)

lemma induction_hall_subgroup_p_in_s {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M) :
    IsPiNumber sᶜ (M.comap (QuotientGroup.mk' N)).index := by
  rw [M.index_comap_of_surjective QuotientGroup.mk_surjective]
  exact hall_pi_prime_index hM

-- Need hN and hpprime and stuff to prove hK? Maybe don't want hK as assumption
-- Get hK during proof of Hall existence
lemma induction_pi_subgroup_p_not_in_s {G : Type*} [Group G] [Finite G] {N K : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hK : Nat.card K = Nat.card M)
    (hM : IsHallPiSubgroup s M) : IsPiSubgroup s K := by
  rw [pi_subgroup_pi_num, hK]
  exact hall_pi_subgroup_pi_subgroup hM

lemma induction_hall_subgroup_p_not_in_s {G : Type*} [Group G] [Finite G] {N K : Subgroup G}
    [N.Normal] {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hN : Nat.card N = p ^ a)
    (hK : Nat.card K = Nat.card M) (hKH : K ≤ M.comap (QuotientGroup.mk' N))
    (hM : IsHallPiSubgroup s M) (hp : p ∉ s) (hpprime : p.Prime) : IsPiNumber sᶜ K.index := by
  rw [step10' hN hK hM hp hpprime hKH, M.index_comap_of_surjective QuotientGroup.mk_surjective, hN]
  exact (in_pi_is_pi_num hp hpprime).pi_num_clos_mul (hall_pi_prime_index hM)

/-- For any group `G` and set `s : Set ℕ` we have that `⊥ : Subgroup G` is
a π-subgroup for `s`. -/
lemma induction_base_pi {G : Type*} [Group G] (s : Set ℕ) : IsPiSubgroup s (⊥ : Subgroup G) := by
  simp only [pi_subgroup_pi_num, Subgroup.mem_bot, Nat.card_eq_fintype_card, Fintype.card_unique]
  exact one_is_pi_num

/-- For any group `G` with order less than or equal to one, and set `s : Set ℕ` we have
that the index of `⊥ : Subgroup G` in `G` is a π'-number. -/
lemma induction_base_hall {G : Type*} [Group G] [Finite G] (s : Set ℕ)
    (hN : Nat.card G ≤ 1) : IsPiNumber sᶜ ((⊥ : Subgroup G).index) := by
  rw [Subgroup.index_bot, le_antisymm hN NeZero.one_le] -- [Group G] gives instance of [Nonempty G]
  exact one_is_pi_num

lemma induction_base_case {G : Type*} [Group G] [Finite G] (s : Set ℕ)
(hN : Nat.card G ≤ 1) : ∃ H : Subgroup G, IsHallPiSubgroup s H :=
  Exists.intro ⊥ ⟨induction_base_pi s, induction_base_hall s hN⟩

/-- Given `G` a finite solvable group and `s : Set ℕ` we have that there exists
a Hall π-subgroup of `G`. -/
theorem hall_existence (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] (s : Set ℕ) :
    ∃ H : Subgroup G, IsHallPiSubgroup s H := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with | ind n hind =>
  by_cases h : 1 < n
  · rw [← hcard] at h hind
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 h
    rcases exists_min_norm_subgroup G with ⟨N, hN⟩
    let : N.Normal := hN.is_min_norm_norm
    rcases prime_power_order' hN with ⟨p, a, ⟨hpprime, ha, haN⟩⟩
    rcases hind (Nat.card (G ⧸ N)) (order_quotient_lt_order_group_prime hpprime ha haN) (G ⧸ N)
      rfl with ⟨M, hM⟩
    let H := M.comap (QuotientGroup.mk' N)
    by_cases hs : p ∈ s
    · refine ⟨H, ⟨induction_pi_subgroup_p_in_s haN hM hs hpprime,
        induction_hall_subgroup_p_in_s hM⟩⟩
    · rcases step9' hM hpprime haN hs with ⟨K, ⟨hK, hKH⟩⟩
      refine Exists.intro K ⟨induction_pi_subgroup_p_not_in_s hK hM,
        induction_hall_subgroup_p_not_in_s haN hK hKH hM hs hpprime⟩
  · rw [not_lt, ← hcard] at h
    exact induction_base_case s h
