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
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ s

def IsPiPrimeNumber (s : Set ℕ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∉ s

/-- If a prime divides a π-number then it must be in π. -/
lemma prime_div_pi_num {s : Set ℕ} {p n : ℕ} (hp : p.Prime) (hn : IsPiNumber s n)
    (hnp : p ∣ n) : p ∈ s := hn p hp hnp

/-- If a prime divides a π'-number then it must not be in π. -/
lemma prime_div_pi_prime_num {s : Set ℕ} {p n : ℕ} (hp : p.Prime) (hn : IsPiPrimeNumber s n)
    (hnp : p ∣ n) : p ∉ s := hn p hp hnp

lemma in_pi_is_pi_num {s : Set ℕ} {p : ℕ} {a : ℕ} (hs : p ∈ s) (hp : p.Prime) :
    IsPiNumber s (p ^ a) := by
  intro n hn hnp
  rw [Nat.prime_eq_prime_of_dvd_pow hn hp hnp]
  exact hs

lemma in_pi_prime_is_pi_prime_num {s : Set ℕ} {p : ℕ} {a : ℕ} (hs : p ∉ s)
    (hp : p.Prime) : IsPiPrimeNumber s (p ^ a) := by
  intro n hn hnp
  rw [Nat.prime_eq_prime_of_dvd_pow hn hp hnp]
  exact hs

/-- If `m n : ℕ` are π-numbers then so is `m * n`. -/
lemma pi_num_clos_mul {s : Set ℕ} {m n : ℕ} (hm : IsPiNumber s m) (hn : IsPiNumber s n) :
    IsPiNumber s (m * n) := by
  intro p hp hmn
  rcases (hp.dvd_or_dvd hmn) with hpm | hpn
  · exact hm p hp hpm
  · exact hn p hp hpn

-- Just a repeat of above, maybe replace by arbitary proposition on primes
lemma pi_prime_num_clos_mul {s : Set ℕ} {m n : ℕ} (hm : IsPiPrimeNumber s m)
    (hn : IsPiPrimeNumber s n) : IsPiPrimeNumber s (m * n) := by
  intro p hp hmn
  rcases (hp.dvd_or_dvd hmn) with hpm | hpn
  · exact hm p hp hpm
  · exact hn p hp hpn

/-- `1 : ℕ` is a π-number for any non-empty set of primes `s`. -/
lemma one_is_pi_num {s : Set ℕ} : IsPiNumber s 1 := by
  intro p hp hp_one
  by_contra hs
  exact hp.not_dvd_one hp_one

lemma one_is_pi_prime_num (s : Set ℕ) : IsPiPrimeNumber s 1 := by
  intro p hp hp_one
  by_contra hs
  exact hp.not_dvd_one hp_one

lemma div_pi_num_is_pi_num {s : Set ℕ} {m n : ℕ} (hn : IsPiNumber s n) (hmn : m ∣ n) :
    IsPiNumber s m :=
  fun p hp hpm ↦ hn p hp (dvd_trans hpm hmn)

lemma pi_num_pi_prime_num_coprime {m n : ℕ} {s : Set ℕ} (hm : IsPiNumber s m)
    (hn : IsPiPrimeNumber s n) : m.Coprime n := by
  by_contra h
  rw [Nat.Prime.not_coprime_iff_dvd] at h
  rcases h with ⟨p, hpprime, hpm, hpn⟩
  apply prime_div_pi_prime_num hpprime hn hpn
  exact prime_div_pi_num hpprime hm hpm

lemma pi_num_pi_prime_num_coprime' {m n : ℕ} {s : Set ℕ} (hm : IsPiPrimeNumber s m)
    (hn : IsPiNumber s n) : m.Coprime n :=
  Nat.Coprime.symm (pi_num_pi_prime_num_coprime hn hm)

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
  hall_subgroup : IsPiPrimeNumber s (H.index)

lemma hall_pi_prime_index {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : IsPiPrimeNumber s (H.index) := h.hall_subgroup

/-- Any Hall π-subgroup is a π-subgroup. -/
lemma hall_pi_subgroup_pi_subgroup {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : IsPiSubgroup s H := h.pi_subgroup

/-- Any Hall π-subgroup is a Hall subgroup. -/
lemma hall_pi_subgroup_hall_subgroup {G : Type*} [Group G] {s : Set ℕ} {H : Subgroup G}
    (h : IsHallPiSubgroup s H) : IsHallSubgroup H :=
  pi_num_pi_prime_num_coprime (hall_pi_subgroup_pi_subgroup h) (hall_pi_prime_index h)

def IsNonTrivNormal {G : Type*} [Group G] (N : Subgroup G) := N.Normal ∧ N ≠ ⊥

lemma is_min_norm_is_non_triv_norm {G : Type*} [Group G] (N : Subgroup G)
    (hN : Minimal IsNonTrivNormal N) : IsNonTrivNormal N := hN.1

lemma is_min_norm_norm {G : Type*} [Group G] {N : Subgroup G} (hN : Minimal IsNonTrivNormal N) :
    N.Normal := (is_min_norm_is_non_triv_norm N hN).1

lemma is_min_norm_not_bot {G : Type*} [Group G] {N : Subgroup G}
    (hN : Minimal IsNonTrivNormal N) : N ≠ ⊥ := (is_min_norm_is_non_triv_norm N hN).2

@[simp]
lemma non_triv_norm_iff {G : Type*} [Group G] (N : Subgroup G) :
    IsNonTrivNormal N ↔ (N.Normal ∧ N ≠ ⊥) := by rfl

/-- In any nontrivial group `G` we have that `⊤ : Subgroup G` is a nontrivial normal
subgroup. -/
lemma top_non_triv_norm (G : Type*) [Nontrivial G] [Group G] :
    IsNonTrivNormal (⊤ : Subgroup G) := by simp

/-- In any finite nontrivial group `G` we have that there exists a minimal normal subgroup
of `G`. -/
theorem exists_min_norm_subgroup (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, Minimal (IsNonTrivNormal) N :=
  exists_minimal_of_wellFoundedLT IsNonTrivNormal (Exists.intro ⊤ (top_non_triv_norm G))

/-- Given a group `G` and a minimal normal subgroup `N : Subgroup G` we have that
for any `K : Subgroup G` normal in `G` and contained in `N`, either `K = ⊥` or
`K = N`. -/
lemma in_min_norm_bot_or_equal {G : Type*} [Group G] {N : Subgroup G}
    (hN : Minimal IsNonTrivNormal N) {K : Subgroup G} [hK : K.Normal] (hKN : K ≤ N) :
    K = ⊥ ∨ K = N := by
  rw [minimal_iff] at hN
  by_cases h : K = ⊥
  · refine Or.inl h
  · refine Or.inr (Eq.symm (hN.2 ⟨hK, h⟩ hKN))

lemma in_min_norm_not_bot {G : Type*} [Group G] {N : Subgroup G} (hN : Minimal IsNonTrivNormal N)
    {K : Subgroup G} [K.Normal] (hK : K ≠ ⊥) (hKN : K ≤ N) : K = N :=
  (in_min_norm_bot_or_equal hN hKN).resolve_left hK

lemma in_min_norm_eq_bot {G : Type*} [Group G] {N : Subgroup G} (hN : Minimal IsNonTrivNormal N)
    {K : Subgroup G} [K.Normal] (hK : K ≠ N) (hKN : K ≤ N) : K = ⊥ :=
  (in_min_norm_bot_or_equal hN hKN).resolve_right hK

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
    [Group.IsSolvable G] (hN : Minimal IsNonTrivNormal N) : IsMulCommutative N := by
  refine Subgroup.commutator_self_eq_bot_iff.1 (in_min_norm_eq_bot hN ?_ N.commutator_le_self)
  exact ne_of_lt (Group.IsSolvable.commutator_lt_of_ne_bot (is_min_norm_not_bot hN))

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

lemma pow_subgroup_is_whole_subgroup {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [Group.IsSolvable G] [IsMulCommutative N] {p : ℕ} (hN : Minimal IsNonTrivNormal N)
    (hpdiv : p ∣ Nat.card N) (hpprime : p.Prime) : (PowSubgroup p N).map N.subtype = N := by
  let : N.Normal := is_min_norm_norm hN
  exact in_min_norm_not_bot hN (subgroup_not_bot_subtype_not_bot
    (pow_subgroup_divisor_not_bot hpdiv hpprime)) (N.map_subtype_le (PowSubgroup p N))

lemma pow_subgroup_whole_group_order {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] [IsMulCommutative N] {p : ℕ} (hN : Minimal IsNonTrivNormal N)
    (hpdiv : p ∣ Nat.card N) (hpprime : p.Prime) {x : N} : x ^ p = 1 := by
  rcases x with ⟨a, ha⟩
  rw [← pow_subgroup_is_whole_subgroup hN hpdiv hpprime] at ha
  simp only [Subgroup.mem_map, in_pow_subgroup, Subgroup.subtype_apply, Subtype.exists,
    SubmonoidClass.mk_pow, Subgroup.mk_eq_one, exists_and_left, exists_prop,
    exists_eq_right_right] at ha ⊢
  exact ha.1

/-- Given a solvable group `G` and a minimal normal subgroup `N` we have that `N` is a
p-group for some prime `p`. -/
theorem elementary_abelian {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hN : Minimal IsNonTrivNormal N) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p N := by
  let : IsMulCommutative N := min_norm_in_solv_is_comm hN
  rcases non_triv_subgroup_has_prime_div (is_min_norm_not_bot hN) with ⟨p, hpprime, hpdiv⟩
  refine Exists.intro p ⟨hpprime, fun x ↦ Exists.intro 1 ?_⟩
  rw [pow_one]
  exact pow_subgroup_whole_group_order hN hpdiv hpprime

/-- Given a solvable group `G` and a minimal normal subgroup `N` we have that `N` has
prime power order. -/
lemma prime_power_order {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hN : Minimal IsNonTrivNormal N) :
    ∃ p n : ℕ, p.Prime ∧ Nat.card N = p ^ n := by
  rcases elementary_abelian hN with ⟨p, hpprime, hpgroup⟩
  let : Fact p.Prime := ⟨hpprime⟩
  rw [IsPGroup.iff_card] at hpgroup
  rcases hpgroup with ⟨n, hn⟩
  refine Exists.intro p (Exists.intro n ⟨hpprime, hn⟩)

--
lemma prime_power_order' {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsSolvable G] (hN : Minimal IsNonTrivNormal N) :
    ∃ p n : ℕ, p.Prime ∧  0 < n ∧ Nat.card N = p ^ n := by
  rcases prime_power_order hN with ⟨p, n, ⟨hpprime, hpN⟩⟩
  refine Exists.intro p (Exists.intro n ⟨hpprime, ⟨?_, hpN⟩⟩)
  sorry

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


/-- Given `N : Subgroup G`, `M : Subgroup (G ⧸ N)`, defining `H : Subgroup G` such that
`H / N = M` we have that `|M| * |N| = |H|`. -/
lemma step1 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} :
    (Nat.card M) * (Nat.card N) = (Nat.card (M.comap (QuotientGroup.mk' N))) := by
  sorry

-- lemma step2 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}


lemma step3 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N H : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} (hNH : N ≤ H) :
    Nat.card (H ⧸ N.subgroupOf H) = Subgroup.relIndex N H := by
  sorry

/-
What is left to show is
· Given H/N = M ≤ G/N we have that |H| = |M| * |N| = |H/N| * |N|
· Given K ≤ G such that |K| = |M| as above we have that |G : K| = |G : H| * |H : K| = |G : H| * |N|
· Same set-up as in first point. Assuming (|N|, |M|) = 1 we have that there exists some
  K : Subgroup G such that |K| = |M|
-/

lemma really_want {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} (hM : (Nat.card N).Coprime (Nat.card M)) :
    ∃ K : Subgroup G, Nat.card K = Nat.card M := by
  let H := M.comap (QuotientGroup.mk' N)
  have : Nat.card (N.subgroupOf H) = Nat.card N := by
    apply Nat.card_congr -- Bijection between two types means that they have same cardinality
    apply MulEquiv.toEquiv
    exact Subgroup.subgroupOfEquivOfLe (QuotientGroup.le_comap_mk' N M) -- N ≤ H
    -- N is isomorphic to itself viewed as a subgroup of H as it is contained in H
  have what : (N.comap H.subtype).index = Nat.card M := by
    rw [Subgroup.index_eq_card]
    apply Nat.card_congr
    apply MulEquiv.toEquiv
    sorry
  have this1 : Nat.card M = (N.subgroupOf H).index := by
    sorry
  rw [← this, this1] at hM
  rcases schur_zassenhaus hM with ⟨K, hK⟩
  have : Nat.card (H ⧸ (N.subgroupOf H)) = Nat.card M := by
    exact Nat.succ_inj.mp (congrArg Nat.succ (id (Eq.symm this1)))
  rw [this] at hK
  use K.map H.subtype
  rw [← hK]
  exact Subgroup.card_subtype H K

lemma really_want' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hpprime : p.Prime) (hN : Nat.card N = p ^ a) (hs : p ∉ s) :
    ∃ K : Subgroup G, Nat.card K = Nat.card M := by
  have : (Nat.card N).Coprime (Nat.card M) := by
    rw [hN]
    exact pi_num_pi_prime_num_coprime' (in_pi_prime_is_pi_prime_num hs hpprime)
      (hall_pi_subgroup_pi_subgroup hM)
  rcases really_want this with ⟨K, hK⟩
  use K
--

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

lemma order_of_subgroup {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (M : Subgroup (G ⧸ N)) : Nat.card (M.comap (QuotientGroup.mk' N)) =
    (Nat.card M) * (Nat.card N) := by
  sorry

lemma simplified {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal] :
    Nat.card G = (Nat.card N) * (Nat.card (G ⧸ N)) := by
  nth_rw 1 [← QuotientGroup.ker_mk' N]
  symm
  apply Subgroup.card_ker_mul_card_of_surjective QuotientGroup.mk_surjective

lemma induction_pi_subgroup_p_in_s {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hN : Nat.card N = p ^ a)
    (hM : IsHallPiSubgroup s M) (hp : p ∈ s) (hpprime : p.Prime) :
    IsPiSubgroup s (M.comap (QuotientGroup.mk' N)) := by
  rw [pi_subgroup_pi_num, order_of_subgroup M, hN]
  exact pi_num_clos_mul (hall_pi_subgroup_pi_subgroup hM) (in_pi_is_pi_num hp hpprime)

lemma induction_hall_subgroup_p_in_s {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M) :
    IsPiPrimeNumber s (M.comap (QuotientGroup.mk' N)).index := by
  rw [M.index_comap_of_surjective QuotientGroup.mk_surjective]
  exact hall_pi_prime_index hM

-- Need hN and hpprime and stuff to prove hK? Maybe don't want hK as assumption
lemma induction_pi_subgroup_p_not_in_s {G : Type*} [Group G] [Finite G] {N K : Subgroup G}
    [N.Normal] {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (_hN : Nat.card N = p ^ a)
    (hK : Nat.card K = Nat.card M) (hM : IsHallPiSubgroup s M) (_hp : p ∉ s)
    (_hpprime : p.Prime) : IsPiSubgroup s K := by
  rw [pi_subgroup_pi_num, hK]
  exact hall_pi_subgroup_pi_subgroup hM

lemma induction_hall_subgroup_p_not_in_s {G : Type*} [Group G] [Finite G] {N K : Subgroup G}
    [N.Normal] {p a : ℕ} {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hN : Nat.card N = p ^ a)
    (hK : Nat.card K = Nat.card M) (hM : IsHallPiSubgroup s M) (hp : p ∉ s)
    (hpprime : p.Prime) : IsPiPrimeNumber s K.index := by
  have : K.index = (M.comap (QuotientGroup.mk' N)).index * Nat.card N := by
    sorry
  rw [this, M.index_comap_of_surjective QuotientGroup.mk_surjective, hN]
  exact pi_prime_num_clos_mul hM.hall_subgroup (in_pi_prime_is_pi_prime_num hp hpprime)

/-- For any group `G` and set `s : Set ℕ` we have that `⊥ : Subgroup G` is
a π-subgroup for `s`. -/
lemma induction_base_pi {G : Type*} [Group G] (s : Set ℕ) : IsPiSubgroup s (⊥ : Subgroup G) := by
  simp only [pi_subgroup_pi_num, Subgroup.mem_bot, Nat.card_eq_fintype_card, Fintype.card_unique]
  exact one_is_pi_num

/-- For any group `G` with order less than or equal to one, and set `s : Set ℕ` we have
that the index of `⊥ : Subgroup G` in `G` is a π'-number. -/
lemma induction_base_hall {G : Type*} [Group G] [Finite G] (s : Set ℕ)
    (hN : Nat.card G ≤ 1) : IsPiPrimeNumber s ((⊥ : Subgroup G).index) := by
  rw [Subgroup.index_bot, le_antisymm hN NeZero.one_le] -- [Group G] gives instance of [Nonempty G]
  exact one_is_pi_prime_num s

lemma induction_base_case {G : Type*} [Group G] [Finite G] (s : Set ℕ)
(hN : Nat.card G ≤ 1) : ∃ H : Subgroup G, IsHallPiSubgroup s H :=
  Exists.intro ⊥ ⟨induction_base_pi s, induction_base_hall s hN⟩

theorem hall_existence (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] (s : Set ℕ) :
    ∃ H : Subgroup G, IsHallPiSubgroup s H := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with | ind n hind =>
  by_cases h : 1 < n
  · rw [← hcard] at h hind
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 h
    rcases exists_min_norm_subgroup G with ⟨N, hN⟩
    let : N.Normal := is_min_norm_norm hN
    rcases prime_power_order' hN with ⟨p, a, ⟨hpprime, ha, haN⟩⟩
    rcases hind (Nat.card (G ⧸ N)) (order_quotient_lt_order_group_prime hpprime ha haN) (G ⧸ N)
      rfl with ⟨M, hM⟩
    let H := M.comap (QuotientGroup.mk' N)
    by_cases hs : p ∈ s
    · refine Exists.intro H ⟨induction_pi_subgroup_p_in_s haN hM hs hpprime,
        induction_hall_subgroup_p_in_s hM⟩
    · rcases really_want' hM hpprime haN hs with ⟨K, hK⟩
      refine Exists.intro K ⟨induction_pi_subgroup_p_not_in_s haN hK hM hs hpprime,
        induction_hall_subgroup_p_not_in_s haN hK hM hs hpprime⟩
  · rw [not_lt, ← hcard] at h
    exact induction_base_case s h

lemma step1' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} :
    (Nat.card M) * (Nat.card N) = Nat.card (M.comap (QuotientGroup.mk' N)) := by
  sorry

lemma step2' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N H : Subgroup G}
    (hNH : N ≤ H) : Nat.card (N.subgroupOf H) = Nat.card N := by
  apply Nat.card_congr -- Bijection between two types means that they have same cardinality
  apply MulEquiv.toEquiv
  exact Subgroup.subgroupOfEquivOfLe hNH

lemma step3' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] (M : Subgroup (G ⧸ N)) :
    (N.subgroupOf (M.comap (QuotientGroup.mk' N))).index = Nat.card M := by
  sorry

lemma step4' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiPrimeNumber s (Nat.card N)) :
    (Nat.card (N.subgroupOf (M.comap (QuotientGroup.mk' N)))).Coprime
    ((N.subgroupOf (M.comap (QuotientGroup.mk' N))).index) := by
    rw [step2' (QuotientGroup.le_comap_mk' N M), step3']
    apply pi_num_pi_prime_num_coprime' hN (hall_pi_subgroup_pi_subgroup hM)

/-- Get existence of the K : Subgroup H such that |K| = |H ⧸ N.subgroupOf N|. -/
lemma step5' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiPrimeNumber s (Nat.card N)) : ∃ K : Subgroup (M.comap (QuotientGroup.mk' N)),
    Nat.card K = Nat.card (((M.comap (QuotientGroup.mk' N))) ⧸
    (N.subgroupOf ((M.comap (QuotientGroup.mk' N))))) := by
  rcases schur_zassenhaus (step4' hM hN) with ⟨K, hK⟩
  use K

lemma step6' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G} [N.Normal]
    {M : Subgroup (G ⧸ N)} (K : Subgroup (M.comap (QuotientGroup.mk' N))) :
    Nat.card ((Subgroup.comap (QuotientGroup.mk' N) M) ⧸
    N.subgroupOf (Subgroup.comap (QuotientGroup.mk' N) M)) = Nat.card M := by
  sorry

lemma step7' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiPrimeNumber s (Nat.card N)) : ∃ K : Subgroup (M.comap (QuotientGroup.mk' N)),
    Nat.card K = Nat.card M := by
  rcases step5' hM hN with ⟨K, hK⟩
  rw [step6' K] at hK
  use K

lemma step8' {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] {M : Subgroup (G ⧸ N)} {s : Set ℕ} (hM : IsHallPiSubgroup s M)
    (hN : IsPiPrimeNumber s (Nat.card N)) : ∃ K : Subgroup G, Nat.card K = Nat.card M := by
  rcases step7' hM hN with ⟨K, hK⟩
  use K.map ((M.comap (QuotientGroup.mk' N)).subtype)
  rw [Subgroup.card_subtype]
  exact hK


