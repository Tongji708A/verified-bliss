# Verified BLISS in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-bliss/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-bliss/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Lattice Signatures and Bimodal Gaussians* by Léo Ducas, Alain Durmus, Tancrède Lepoint, and Vadim Lyubashevsky (CRYPTO 2013, [IACR ePrint 2013/383](https://eprint.iacr.org/2013/383)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and reduction invariants of **BLISS** (kernel trust level 0):

- **NTRU `mod 2q` Sign-Annihilation Verification (`NTRUKeyEquation.lean`)**: Formal proof of BLISS's signature verification congruence `(A z + q c) mod 2q = A y mod 2q` under `A S ≡ q (mod 2q)`, showing exact cancellation of the secret sign choice `(-1)^b ∈ {-1, +1}`, alongside `BLISS-I` (`q = 12289, n = 512`) NTT divisibility (`1024 ∣ q - 1`).
- **Bimodal `cosh` Rejection & Table Margins (`BimodalCoshRejection.lean`)**: Sign-independence of the bimodal Gaussian mixture `G(z - (-1)^b S c) + G(z + (-1)^b S c)`, unit-interval acceptance bounds under `||S c||^2 ≤ N_κ`, and `(1 + eps)` Bernoulli lookup quantization safety margins.
- **`z_2^†` Dropped-Bits Compression (`DroppedBitsCompression.lean`)**: Centered Euclidean `roundDrop`/`remDrop` decomposition, exact carry recovery `⌊A y + q c - z_2⌉_d + z_2^† = ⌊A y + q c⌉_d`, and the tight `< 3 · 2^(d-1)` compression distortion bound.
- **`mod 2q -> mod q` 2-Forking SIS Extraction (`BLISSForkingSIS.lean`)**: Mechanization of Theorem 3.2's two-modulus trick: projecting a `mod 2q` forking collision modulo `q` annihilates `q(c_1 - c_2)` to yield a homogeneous `mod q` SIS solution, while the `mod 2q` parity gap forbids the trivial zero witness `Δz = 0` for distinct binary challenges.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| NTRU `A S ≡ q (mod 2q)` structure & sign-independent `(A z + q c) mod 2q` verification | `blissSign_sq`, `bliss_key_congruence_structure`, `bliss_ntru_dot_is_q_mod_2q`, `bliss_signed_dot_multiple`, `bliss_verification_mod_2q`, `bliss_ntru_odd_parity`, `bliss_class_i_modulus` | [`NTRUKeyEquation.lean`](VerifiedBliss/NTRUKeyEquation.lean) |
| Bimodal kernel sign-invariance, acceptance bounds, and Bernoulli quantization margin | `blissSignVal_sq`, `bimodal_kernel_sign_free`, `bliss_acceptance_unit_interval`, `bliss_gram_norm_bound_monotone`, `bernoulli_table_quantization_margin` | [`BimodalCoshRejection.lean`](VerifiedBliss/BimodalCoshRejection.lean) |
| Shifted `dropBits` compression, `z_2^†` carry recovery, and `< 3 · 2^(d-1)` distortion bound | `roundDrop_reconstruct`, `remDrop_half_open_bounds`, `remDrop_abs_le`, `z2_dagger_carry_exact`, `z2_dagger_as_rem_diff`, `z2_dagger_norm_bound` | [`DroppedBitsCompression.lean`](VerifiedBliss/DroppedBitsCompression.lean) |
| Theorem 3.2 `mod 2q -> mod q` challenge annihilation & non-triviality of extracted SIS witness | `mod_2q_to_mod_q_annihilates_challenge`, `mod_2q_prevents_trivial_zero_collision`, `bliss_linear_part_diff`, `bliss_extracted_sis_bound` | [`BLISSForkingSIS.lean`](VerifiedBliss/BLISSForkingSIS.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of BLISS, two subtle specification and boundary problems surfaced and were formally resolved:

1. **Trivial Zero-Collision Risk After `mod 2q → mod q` Challenge Annihilation ([`BLISSForkingSIS.lean`](VerifiedBliss/BLISSForkingSIS.lean))**:
   - **Open Problem During Verification**: Unlike unimodal Fiat–Shamir lattice signatures, BLISS uses `A S ≡ q (mod 2q)` so that reducing two forking transcripts modulo `q` annihilates the challenge difference `(c_1 - c_2) q`. In formalizing Theorem 3.2, a critical gap appears: once `(c_1 - c_2)` vanishes modulo `q`, why cannot `L_1 - L_2 = 0` hold trivially even when `c_1 ≠ c_2`, yielding the useless zero vector instead of a nontrivial SIS solution?
   - **Our Solution**: Alongside homogeneous `q`-divisibility (`mod_2q_to_mod_q_annihilates_challenge`), we prove `mod_2q_prevents_trivial_zero_collision` and `bliss_extracted_sis_bound`: if `L_1 = L_2` while distinct binary challenges satisfy `|c_1 - c_2| ≤ 1` (`c_1 ≠ c_2`), the `mod 2q` verification congruence forces `q · (±1) = 2 q k`, a contradiction for every `q > 0`.
2. **Half-Open `dropBits` Carry Asymmetry & Bernoulli Quantization Margin ([`DroppedBitsCompression.lean`](VerifiedBliss/DroppedBitsCompression.lean), [`BimodalCoshRejection.lean`](VerifiedBliss/BimodalCoshRejection.lean))**:
   - **Open Problem During Verification**: Naive C implementations of BLISS suffered precision and carry-boundary discrepancies when treating `2^d` dropped-bit remainders as symmetric closed intervals or using tight transcendental lookup tables.
   - **Our Solution**: We prove exact half-open remainder bounds `[-2^(d-1), 2^(d-1))` (`remDrop_half_open_bounds`), derive the strict carry-hint norm bound (`z2_dagger_norm_bound`), and formalize the quantization safety margin (`bernoulli_table_quantization_margin`).

## Scope

This repository mechanizes the `mod 2q` NTRU sign-annihilation identity, bimodal mixture symmetry, `z_2^†` bit-dropping compression bounds, and Theorem 3.2's dual-modulus Ring-SIS extraction algebra for BLISS. Continuous/discrete Gaussian Rényi-divergence bounds, cache-timing side-channel countermeasures for CDT/Bernoulli samplers, and QROM/ROM forking probabilities remain outside the mechanized scope.

## Axiom Audit

[`VerifiedBliss/Audit/Axioms.lean`](VerifiedBliss/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBliss/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_bliss,
  author       = {Xu, Hao},
  title        = {{Verified BLISS}: A {Lean~4} Formalization of {Mod-2q} Sign Annihilation, Bimodal Rejection, and {SIS} Extraction for {BLISS}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-bliss}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Lattice Signatures and Bimodal Gaussians* by Léo Ducas, Alain Durmus, Tancrède Lepoint, and Vadim Lyubashevsky (CRYPTO 2013, [IACR ePrint 2013/383](https://eprint.iacr.org/2013/383)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
