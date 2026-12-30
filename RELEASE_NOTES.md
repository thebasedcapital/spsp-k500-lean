# Proof, from first principles.

Most composite numbers give themselves away almost immediately under standard primality tests. This one doesn't. Built from three giant primes moving in lockstep, it passes as prime across a longer unbroken streak of checks than any composite number ever found, before finally revealing itself on the very next test.

This release brings complete, machine-checked certainty to that discovery. Every step of the proof is verified directly inside the Lean kernel from the ground up, with no external math libraries, no unproved assumptions, and no shortcuts.

## Highlights

- **Nothing taken on faith.** The three prime factors, their exact product, and the Carmichael structure binding them together are proved step by step from elementary arithmetic inside the Lean kernel.
- **Every check accounted for.** Every prime test the number fools, along with every composite base in between, is formally verified right up to the exact prime check where the disguise finally breaks.
- **Built for effortless audit.** The mathematical claims live in `Challenge.lean`, completely separated from their proofs in `Solution.lean`, so anyone can audit what is proved in seconds.
- **One command, start to finish.** Run `./verify.sh` to build the package, verify that zero custom axioms or shortcuts were used, and replay the entire proof from scratch in a fresh standalone kernel.

## Verify

```bash
tar -xzf spsp_k500_lean_v1.0.0.tar.gz
cd spsp_k500_lean
shasum -a 256 -c SHA256SUMS.txt
./verify.sh
```

## Companion Links

- **Record & Certificate Repository:** [thebasedcapital/spsp-k500-record](https://github.com/thebasedcapital/spsp-k500-record)
- **Zenodo Archive:** [doi.org/10.5281/zenodo.25775521](https://doi.org/10.5281/zenodo.25775521)
