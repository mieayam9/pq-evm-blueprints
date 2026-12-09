module
/- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0 -/
public import EthLib.Consensus.Transition.Preregistrations
@[expose] public section

namespace EthLib.Consensus
open Base
variable {preset : Preset} {fork : Base.Fork}

private theorem keepNewest {α : Type} (xs : Array α) (expiry : α → Epoch)
    {old new : Epoch} (ordered : old ≤ new) :
    (xs.filter (fun x => decide (old < expiry x))).filter
        (fun x => decide (new < expiry x)) =
      xs.filter (fun x => decide (new < expiry x)) := by
  rw [Array.filter_filter]
  congr 1
  funext x
  by_cases h : new < expiry x
  · have hOld : old < expiry x := by
      change old.toNat < (expiry x).toNat
      exact Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp ordered) (UInt64.lt_iff_toNat_lt.mp h)
    simp [h, hOld]
  · simp [h]

/-- If only the bid changes and its epoch does not decrease, pruning at the older
    bid before pruning at the newer bid is redundant. Both queues and every
    other field of the resulting state agree. No request is applied between
    the two expiry passes. -/
theorem processPreregistrationExpiry_bidAdvance
    (st : BeaconState preset fork) (pq : .pq ≤ fork)
    (bid : ExecutionPayloadBid preset fork)
    (ordered : computeEpochAtSlot preset
        (st.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot ≤
      computeEpochAtSlot preset bid.slot) :
    processPreregistrationExpiry
        { processPreregistrationExpiry st with latestExecutionPayloadBid := fun _ => bid } =
      processPreregistrationExpiry { st with latestExecutionPayloadBid := fun _ => bid } := by
  simp only [processPreregistrationExpiry, pq, ↓reduceDIte]
  rw [keepNewest _ _ ordered, keepNewest _ _ ordered]

/-- A nondecreasing bid slot provides the epoch order needed for coalescing. -/
theorem processPreregistrationExpiry_bidSlotAdvance
    (st : BeaconState preset fork) (pq : .pq ≤ fork)
    (bid : ExecutionPayloadBid preset fork)
    (ordered : (st.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot ≤ bid.slot) :
    processPreregistrationExpiry
        { processPreregistrationExpiry st with latestExecutionPayloadBid := fun _ => bid } =
      processPreregistrationExpiry { st with latestExecutionPayloadBid := fun _ => bid } := by
  apply processPreregistrationExpiry_bidAdvance st pq bid
  simp only [computeEpochAtSlot, UInt64.le_iff_toNat_le, UInt64.toNat_div]
  exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp ordered)

/-- Exact criterion for omitting the earlier pass on a single queue. This
    does not assume that the replacement bid is chronologically newer. -/
private theorem keepExactly {α : Type} (xs : Array α) (expiry : α → Epoch)
    (old new : Epoch) :
    (xs.filter (fun x => decide (old < expiry x))).filter
        (fun x => decide (new < expiry x)) =
      xs.filter (fun x => decide (new < expiry x)) ↔
      ∀ x ∈ xs, new < expiry x → old < expiry x := by
  have swap :
      (xs.filter (fun x => decide (old < expiry x))).filter
          (fun x => decide (new < expiry x)) =
      (xs.filter (fun x => decide (new < expiry x))).filter
          (fun x => decide (old < expiry x)) := by
    rw [Array.filter_filter, Array.filter_filter]
    congr 1
    funext x
    exact Bool.and_comm _ _
  rw [swap]
  rw [Array.filter_eq_self]
  simp only [Array.mem_filter, decide_eq_true_eq]
  constructor
  · intro h x hMem hNew
    exact h x ⟨hMem, hNew⟩
  · intro h x hx
    exact h x hx.1 hx.2

/-- The exact observable condition for coalescing the two checks: every
    preregistration that the replacement bid would retain also passed the first
    cutoff. Both ordered lists belong to the real consensus state. -/
theorem processPreregistrationExpiry_bidAdvance_exact
    (st : BeaconState preset fork) (pq : .pq ≤ fork)
    (bid : ExecutionPayloadBid preset fork) :
    processPreregistrationExpiry
        { processPreregistrationExpiry st with latestExecutionPayloadBid := fun _ => bid } =
      processPreregistrationExpiry { st with latestExecutionPayloadBid := fun _ => bid } ↔
    (∀ v ∈ (st.validatorPreregistrations pq).data,
      computeEpochAtSlot preset bid.slot < v.expiryEpoch →
      computeEpochAtSlot preset
        (st.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot < v.expiryEpoch) ∧
    (∀ b ∈ (st.builderPreregistrations pq).data,
      computeEpochAtSlot preset bid.slot < b.expiryEpoch →
      computeEpochAtSlot preset
        (st.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot < b.expiryEpoch) := by
  constructor
  · intro h
    have hv := congrArg (fun s : BeaconState preset fork => (s.validatorPreregistrations pq).data) h
    have hb := congrArg (fun s : BeaconState preset fork => (s.builderPreregistrations pq).data) h
    simp only [processPreregistrationExpiry, pq, ↓reduceDIte] at hv hb
    exact ⟨(keepExactly _ _ _ _).mp hv, (keepExactly _ _ _ _).mp hb⟩
  · intro ⟨hv, hb⟩
    simp only [processPreregistrationExpiry, pq, ↓reduceDIte]
    rw [(keepExactly _ _ _ _).mpr hv, (keepExactly _ _ _ _).mpr hb]

#print axioms processPreregistrationExpiry_bidAdvance
#print axioms processPreregistrationExpiry_bidSlotAdvance
#print axioms processPreregistrationExpiry_bidAdvance_exact
end EthLib.Consensus
