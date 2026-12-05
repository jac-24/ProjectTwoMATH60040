# Project Two

In this file I prove Hall's existence theorem which states that every finite solvable group
contains a Hall π-subgroup.

## Main definitions

- `IsPiSubgroup` : This is a subgroup which has order a π-number.
- `IsHallPiSubgroup` : This is a subgroup which is a π-subgroup and whose index
is a π'-number.
- `Subgroup.MinNorm` : This is a nontrivial normal subgroup which is minimal with respect
to inclusion of subgroups.

## Main results

- `prime_power_order` : Given `G` a finite solvable group and `N : Subgroup G` minimal normal
we have that `N` has prime power order.
- `hall_existence` : Given `G` a finite solvable group and `s : Set ℕ` we have that there exists
a Hall π-subgroup of `G`.

## References
- [I. Martin Isaacs. Finite Group Theory, volume 92 of Graduate Studies in Mathematics. American
Mathematical Society.]
