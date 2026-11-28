# Acquisition after a demand is revealed

Let the original value lie in a group X. Its preparation is a homomorphism A. Cold observations are homomorphisms Pᵢ and the requested output is another homomorphism D. Their codomains may contain entire vectors. A reader can select its next address from the prepared value and the contents of all pages it has opened. Fix a feasibility predicate F on address lists. For example, one may bound the total charge of a list, prohibit an address order, or restrict the number of changes between memory banks.

**Exact criterion.** A deterministic reader correct for every input and satisfying F on every actual route exists precisely when there is a fixed list s with F(s) and

$$\ker A\;\cap\bigcap_{i\in s}\ker P_i\ \subseteq\ \ker D.$$

Follow the reader on the identity of X. Every element of the intersection on this route produces the same prepared value and the same answers at every visited address. Its requested output is the identity. Conversely, apply the inclusion to the difference of any two inputs with identical observations. Their outputs agree, so reading the fixed list suffices. The proof allows noncommutative groups. Separate demands can have different lists. A vector demand requires one list sufficient for all its components. The kernel model assumes that the pages have already been produced and stored. Construction and persistence of the preparation and pages have their own charges.

The binary scalar case for systematic coordinate probes is closely related to the equivalence between linear data structures and Hamming distance to a subspace. The generalized signature here covers ordered feasibility predicates, homomorphisms of arbitrary groups and joint outputs. [Ramamoorthy and Rashtchian, ITCS 2020](https://doi.org/10.4230/LIPIcs.ITCS.2020.35)

**Finite implementation.** Each binary page in the verifier returns a tuple of parities. For each candidate list, solve the simultaneous row-span problem by binary elimination or by exhaustive XOR combinations. The included solver enumerates subsets for positive additive costs, then emits XOR programs. With m distinct pages, n raw bits and d prepared forms, a subset search with elimination costs at most 2ᵐ times a polynomial in these dimensions and the total number of page rows. The proof also gives a decoder by choice of a representative on every attainable fiber. The executable realizes this decoder constructively in the finite binary class.

The verifier covers the 16 subspaces of the three-bit dual for both preparation and demand in four page dictionaries. It independently enumerates dynamic decision trees using fibers of actual states. With seven binary coordinates, four prepared parities of the Hamming code allow every scalar parity to use at most one raw probe. The seven raw coordinates must remain available. This construction uses nine XORs to form the four preparation bits independently. Three bits of linear preparation cover at most 8 · 8 of the 128 query vectors at radius one. With two independent single-bit outputs and empty preparation, a budget of one coordinate works separately and fails for their joint output.

**Where adaptivity helps.** For a nonlinear selector, reading the selector and the chosen input costs two probes. Every fixed list requires all three. Even a linear demand c can benefit from a nonlinear prepared pair. For input (s,a,b,c), store s and the XOR of c with whichever of a,b the bit s selects. A single adaptive read of a or b recovers c. A fixed list needs both. This decoder pays for two prepared bits and two cold bits.

**A late scalar control.** Repeatedly applying the scalar recurrence h ↦ αh + v evaluates a polynomial in the decay α. If histories have degree less than the number of available distinct decay values, correct answers at every such setting force any early encoder to be injective. This follows by interpolation even for arbitrary encoders. For two unit pulses in different slots the two possible outputs are α and 1. An order-blind representation has exact worst-case absolute error (1−α)/2 when α≤1, attained by their midpoint. These exact conclusions concern exogenous, fixed controls and exact recovery unless a tolerance is stated.

## Verification

The nine theorems are in `PaidPageAcquisition.lean`. Two independent type checks in `PaidAcquisitionPins.lean` freeze the principal contracts. The finite verifier requires only the Python standard library.

```text
python scripts/check_paid_pages.py --smoke
python scripts/check_paid_pages.py --out new-exact-results.json
lake build
python3 scripts/verify_acquisition.py . new-build-evidence --cache /path/to/pinned-cache
```

The cache verifier expects the pinned Lean version to be installed with elan on Linux. It checks the revisions in the supplied Lake cache, compiles every default target and inspects each new theorem's axioms. A zero message, zero pages and the zero demand give a valid degenerate case. In the interpolation statement a nonempty finite family of distinct settings contains the zero polynomial among its attainable histories.
