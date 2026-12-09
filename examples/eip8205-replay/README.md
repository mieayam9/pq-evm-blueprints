# Reproduce the isolated EIP-8205 expiry replay

This is a runnable companion to [PQ EVM Blueprints PR #502](https://github.com/MuncleUscles/pq-evm-blueprints/pull/502). It uses the real `processPreregistrationExpiry` transition at [EthLib `7e6e4b9152`](https://github.com/ethereum/EthLib/tree/7e6e4b9152463e04e21d1597bcfcd17cd3ca823c) and a synthetic `Preset.minimal` state with tagged records. It is **not** a mainnet trace, a wall-clock or gas benchmark, or a proposal to skip a live consensus step.

## Run locally

With Python 3.12+ and Lean 4.36.0 installed:

```sh
git clone https://github.com/ethereum/EthLib.git
git -C EthLib checkout --detach 7e6e4b9152463e04e21d1597bcfcd17cd3ca823c
python3 run.py ./EthLib "$(lean --print-prefix)/bin/lean"
```

Run from this demo directory. The runner checks SHA-256 hashes of the 127 imported EthLib source modules, builds the needed closure with the kernel, and executes both scenarios. First build takes longer. After fetching EthLib and Lean, reproduction is offline; it needs no wallet, Docker, or credentials.

## Expected output

| Bid slot | Eager: two sweeps | Coalesced: one sweep | Queue entries checked |
|---|---|---|---|
| 15 → 16 (epochs 1 → 2) | Validator IDs 11, 14; builder IDs 23, 24 | Same IDs, same order, same complete state | 14 → 8 |
| 16 → 15 (epochs 2 → 1) | Validator IDs 11, 14; builder IDs 23, 24 | Also retains validator 13 and builder 22 | 12 → 8, but **not equivalent** |

Each sweep checks each entry it receives. The counts are therefore derived from the queue sizes on this fixture, not from timing measurements. The second case is a synthetic control, not a claim that a bid can move backwards in a valid chain transition.

`ReplayDemo.lean` runs both paths, rejects unexpected output, and proves `forwardFullState` and `backwardDifferentState` in Lean. The optimized segment assumes no reads from or writes to either queue between passes. The observed result is recorded in [demo.log](demo.log).

License: CC0-1.0 OR MIT OR Apache-2.0. EthLib is imported under its own upstream license.
