/- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0 -/
module

meta import all EthLib.Serialization.Ssz.Typed.Basic
meta import EthLib.Consensus.Transition.Preregistrations
import EthLib.Consensus.Transition.Preregistrations
import PreregistrationExpiry

namespace ReplayDemo
open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz
abbrev P := Preset.minimal
abbrev S := BeaconState P .pq
abbrev B := ExecutionPayloadBid P .pq
private def zero32 : Bytes32 := Vector.replicate 32 0

def bid (slot : Consensus.Slot) : B where
  parentBlockHash := zero32
  parentBlockRoot := zero32
  blockHash := zero32
  prevRandao := zero32
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := 0
  slot := slot
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun _ => by simp⟩
  executionRequestsRoot := zero32

private def vr (tag : UInt8) (expiry : Epoch) : ValidatorPreregistration :=
  ⟨⟨Vector.replicate 32 tag⟩, zero32, zero32, expiry⟩

private def br (tag : UInt8) (expiry : Epoch) : BuilderPreregistration :=
  ⟨⟨Vector.replicate 32 tag⟩, zero32, expiry⟩

@[noinline, nospecialize] private def rooted {α : Type} [SszType α] {n : Nat}
    (xs : Vector α n) : RootedVector α n :=
  .ofVector xs

/-- Synthetic typed state. The fixture is not a finalized chain snapshot. -/
def fixture (bidSlot : Consensus.Slot) : S where
  genesisTime := 0
  genesisValidatorsRoot := zero32
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, zero32, zero32, zero32⟩
  blockRoots := rooted (Vector.replicate _ zero32)
  stateRoots := rooted (Vector.replicate _ zero32)
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun h => (by decide : ¬ Fork.pq < Fork.hegota) h |>.elim
  eth1DataVotes := fun h => (by decide : ¬ Fork.pq < Fork.hegota) h |>.elim
  eth1DepositIndex := fun h => (by decide : ¬ Fork.pq < Fork.hegota) h |>.elim
  validators := .ofData #[] fun _ => by simp
  balances := ⟨#[], fun _ => by simp⟩
  randaoMixes := rooted (Vector.replicate _ zero32)
  slashings := rooted (Vector.replicate _ 0)
  previousEpochAttestations := fun h => (by decide : ¬ Fork.pq < Fork.altair) h |>.elim
  currentEpochAttestations := fun h => (by decide : ¬ Fork.pq < Fork.altair) h |>.elim
  previousEpochParticipation := fun _ => ⟨#[], fun _ => by simp⟩
  currentEpochParticipation := fun _ => ⟨#[], fun _ => by simp⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, zero32⟩
  currentJustifiedCheckpoint := ⟨0, zero32⟩
  finalizedCheckpoint := ⟨0, zero32⟩
  inactivityScores := fun _ => ⟨#[], fun _ => by simp⟩
  currentSyncCommittee := fun h => (Nat.lt_irrefl _ h.2).elim
  nextSyncCommittee := fun h => (Nat.lt_irrefl _ h.2).elim
  latestExecutionPayloadHeader := fun h => (by decide : ¬ Fork.pq < Fork.glamsterdam) h.2 |>.elim
  latestBlockHash := fun _ => zero32
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], by simp⟩
  depositRequestsStartIndex := fun h => (by decide : ¬ Fork.pq < Fork.hegota) h.2 |>.elim
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun _ => by simp⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun _ => by simp⟩
  pendingConsolidations := fun _ => ⟨#[], fun _ => by simp⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => by
    change ProgressiveList Builder
    exact ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ =>
    rooted (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => bid bidSlot
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun _ => by simp⟩
  ptcWindow := fun _ => rooted (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun h => (Nat.lt_irrefl _ h.2).elim
  builderPqRegistrations := fun h => (Nat.lt_irrefl _ h.2).elim
  validatorPreregistrations := fun _ => ⟨#[vr 11 3, vr 12 1, vr 13 2, vr 14 3]⟩
  builderPreregistrations := fun _ => ⟨#[br 21 1, br 22 2, br 23 4, br 24 3]⟩
  aggregationCommitteeWindow := fun _ => Vector.replicate _ ⟨#[]⟩

private def replace (s : S) (newSlot : Consensus.Slot) : S :=
  {s with latestExecutionPayloadBid := fun _ => bid newSlot}

def eager (s : S) (newSlot : Consensus.Slot) : S :=
  processPreregistrationExpiry (replace (processPreregistrationExpiry s) newSlot)

def coalesced (s : S) (newSlot : Consensus.Slot) : S :=
  processPreregistrationExpiry (replace s newSlot)

def view (s : S) : Array (UInt8 × Epoch) × Array (UInt8 × Epoch) :=
  ((s.validatorPreregistrations (by decide)).data.map (fun r => (r.pubkey.bytes[0], r.expiryEpoch)),
   (s.builderPreregistrations (by decide)).data.map (fun r => (r.pubkey.bytes[0], r.expiryEpoch)))

def count (s : S) : Nat :=
  (s.validatorPreregistrations (by decide)).data.size +
    (s.builderPreregistrations (by decide)).data.size

theorem forwardFullState : eager (fixture 15) 16 = coalesced (fixture 15) 16 := by
  apply processPreregistrationExpiry_bidSlotAdvance (fixture 15) (by decide) (bid 16)
  decide

theorem backwardDifferentState : eager (fixture 16) 15 ≠ coalesced (fixture 16) 15 := by
  intro h
  have hval :=
    ((processPreregistrationExpiry_bidAdvance_exact (fixture 16) (by decide) (bid 15)).mp h).1
  have present : vr 13 2 ∈ ((fixture 16).validatorPreregistrations (by decide)).data := by
    change vr 13 2 ∈ #[vr 11 3, vr 12 1, vr 13 2, vr 14 3]
    simp
  have atEarlier : computeEpochAtSlot P (bid 15).slot < (vr 13 2).expiryEpoch := by decide
  have contradiction := hval (vr 13 2) present atEarlier
  exact (by decide : ¬ (2 : Epoch) < 2) contradiction

def runCase (oldSlot newSlot : Consensus.Slot) (expectEqual : Bool)
    (expectedEager expectedCoalesced : Array (UInt8 × Epoch) × Array (UInt8 × Epoch))
    (expectedChecks : Nat × Nat) : IO Unit := do
  let s := fixture oldSlot
  let e := eager s newSlot
  let c := coalesced s newSlot
  let ev := view e
  let cv := view c
  IO.println s!"bid slot {oldSlot} → {newSlot}; epochs {computeEpochAtSlot P oldSlot} → {computeEpochAtSlot P newSlot}"
  IO.println s!"  Eager     (validator, builder): {repr ev}"
  IO.println s!"  Coalesced (validator, builder): {repr cv}"
  let checks := (count s + count (processPreregistrationExpiry s), count s)
  IO.println s!"  Queue entries inspected: eager {checks.1}, coalesced {checks.2}"
  unless ev == expectedEager && cv == expectedCoalesced && checks == expectedChecks &&
      (ev == cv) == expectEqual do
    throw (IO.userError "Unexpected replay result")

private def retainedAt2 : Array (UInt8 × Epoch) × Array (UInt8 × Epoch) :=
  (#[(11, 3), (14, 3)], #[(23, 4), (24, 3)])

private def retainedAt1 : Array (UInt8 × Epoch) × Array (UInt8 × Epoch) :=
  (#[(11, 3), (13, 2), (14, 3)], #[(22, 2), (23, 4), (24, 3)])

#eval runCase 15 16 true retainedAt2 retainedAt2 (14, 8)
#eval runCase 16 15 false retainedAt2 retainedAt1 (12, 8)
#print axioms forwardFullState
#print axioms backwardDifferentState

end ReplayDemo
